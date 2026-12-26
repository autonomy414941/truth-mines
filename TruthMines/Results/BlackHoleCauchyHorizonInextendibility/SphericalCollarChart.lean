module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.Statement
public import TruthMines.Results.AsymptoticallyKasnerInextendibility.BoundaryBoxChart
public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chartwise Double-Null Geometry, Koszul Connection Identities, and Gram–Schmidt Screen Frame on `SphericalSpin2CauchyHorizon4`

Shared chart-level geometric infrastructure for Parts 1b and 2 of
`Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility`:
1. Maximal-atlas 4D coordinate charts `collarChart4 H i : OpenPartialHomeomorph M Vec4` mapping
   `q ∈ H.collarSet ∩ H.ϑ_coord ⁻¹' (H.e_chart i).source` to `(u, v, y⁰, y¹)`.
2. Exact identification of the coordinate basis `AtlasChart.field (collarChart4 H i) (basisVec4 k)`
   and the `b_v dv` double-null metric matrix `sphericalDoubleNullMat4`.
3. Smoothness of `Ω_chart`, `γ_chart`, `bv_chart` on `(collarChart4 H i).target` and construction
   of the smooth null/screen frame `(L_field, E₄_field, E₁_field, E₂_field)` on
   `(collarChart4 H i).source`.
4. Koszul connection identities proving `∇_{E₄} E₄ = 0`, screen integrability `g(E₄, [E₁, E₂]) = 0`,
   exact agreement between `chiScreen4` and `H.χ_incoming`, `L¹(dv)` bounds on `Ω² tr χ` and
   `Ω² ω_spin`, and the `loweredRiemann` bridge `psiAlphaTf4 = -psi_tf`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.AsymptoticallyKasnerInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ## Section 0: Lightweight 4D Chart & Tangent-Bundle Helpers -/

/-- Explicit 4-vector constructor `(x₀, x₁, x₂, x₃) ∈ Vec4`. -/
def mkVec4 (x₀ x₁ x₂ x₃ : ℝ) : Vec4 :=
  WithLp.toLp 2 ![x₀, x₁, x₂, x₃]

@[simp] lemma mkVec4_zero (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 0 = x₀ := rfl
@[simp] lemma mkVec4_one (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 1 = x₁ := rfl
@[simp] lemma mkVec4_two (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 2 = x₂ := rfl
@[simp] lemma mkVec4_three (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 3 = x₃ := rfl

/-- Coordinate directional derivative `∂_μ f(x)` along `basisVec4 μ`. -/
def pderiv4 (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  fderiv ℝ f x (basisVec4 μ)

/-- Smoothness on `U ⊆ M` of a tangent vector field `X` on a 4-manifold `M`. -/
abbrev SmoothTangentFieldOn4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (U : Set M) (X : PseudoRiemannianMetric.TangentField I₄ M) : Prop :=
  ContMDiffOn I₄ (𝓘(ℝ, Vec4)).tangent ∞
    (fun q => TotalSpace.mk' Vec4 (E := TangentSpace I₄) q (X q)) U

/-- Differentiability at `p ∈ M` of a tangent vector field `X` on a 4-manifold `M`. -/
abbrev MDiffTangentFieldAt4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (X : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : Prop :=
  MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
    (fun q => TotalSpace.mk' Vec4 (E := TangentSpace I₄) q (X q)) p

/-- Metric coefficients in an atlas chart `c : OpenPartialHomeomorph M Vec4`. -/
def metricInChart4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) : Sym2Field4 :=
  fun y i j =>
    let x := c.symm y
    g.form x (AtlasChart.field c (basisVec4 i) x) (AtlasChart.field c (basisVec4 j) x)

lemma metricInChart4_contDiffAt {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4)
    (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) (j k : Fin 4)
    {z : Vec4} (hz : z ∈ c.target) :
    ContDiffAt ℝ ∞ (fun y => metricInChart4 g c y j k) z := by
  have hp : c.symm z ∈ c.source := c.map_target hz
  have hi : ContMDiffAt I₄ I₄ ∞ c.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas hchart hz
  exact ((AtlasChart.metricField_smooth g c hchart hp (basisVec4 j) (basisVec4 k)).comp z hi).contDiffAt

lemma exists_chartBasis4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source) :
    ∃ B : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p),
      (∀ a, B a = AtlasChart.field c (basisVec4 a) p) ∧
      ∀ v k, B.equivFun v k = (mvfderiv I₄ c p v) k := by
  obtain ⟨C, hC⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hchart hp
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map C.symm.toLinearEquiv
  let frame := fun n : Fin 4 => AtlasChart.field c (basisVec4 n)
  have push (n : Fin 4) : C (frame n p) = basisVec4 n := by
    change C.toContinuousLinearMap (frame n p) = _
    rw [hC]
    exact AtlasChart.push_field c hchart _ hp
  have basis_eq (n : Fin 4) : B n = frame n p := by
    apply C.injective
    rw [push]
    change C (C.symm ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis n)) = basisVec4 n
    rw [C.apply_symm_apply]
    exact EuclideanSpace.basisFun_apply (Fin 4) ℝ n
  have repr_eq (v : TangentSpace I₄ p) (k : Fin 4) : B.equivFun v k = (C v) k := by
    rw [Module.Basis.equivFun_apply]
    change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr (C v) k = _
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  refine ⟨B, basis_eq, ?_⟩
  intro v k
  rw [repr_eq]
  change (C.toContinuousLinearMap v) k = _
  rw [hC]

/-! ## Section 1: 4D Collar Coordinate Projections and `collarChart4` -/

/-- Index map `Fin 2 → Fin 4` sending `0 ↦ 2`, `1 ↦ 3`. -/
def angIdx4 (A : Fin 2) : Fin 4 :=
  if A = 0 then 2 else 3

@[simp] lemma angIdx4_zero : angIdx4 0 = 2 := rfl
@[simp] lemma angIdx4_one : angIdx4 1 = 3 := rfl

/-- Angular projection `Vec4 → Vec2` extracting `(z 2, z 3)`. -/
def angProj4 (z : Vec4) : Vec2 :=
  WithLp.toLp 2 ![z 2, z 3]

/-- Longitudinal-transverse projection `Vec4 → Vec2` extracting `(z 0, z 1)`. -/
def uvProj4 (z : Vec4) : Vec2 :=
  WithLp.toLp 2 ![z 0, z 1]

/-- Coordinate assembly `(u, v, y) ↦ (u, v, y 0, y 1) ∈ Vec4`. -/
def mkCollarVec4 (u v : ℝ) (y : Vec2) : Vec4 :=
  mkVec4 u v (y 0) (y 1)

@[simp] lemma angProj4_apply_zero (z : Vec4) : angProj4 z 0 = z 2 := rfl
@[simp] lemma angProj4_apply_one (z : Vec4) : angProj4 z 1 = z 3 := rfl

@[simp] lemma uvProj4_apply_zero (z : Vec4) : uvProj4 z 0 = z 0 := rfl
@[simp] lemma uvProj4_apply_one (z : Vec4) : uvProj4 z 1 = z 1 := rfl

@[simp] lemma mkCollarVec4_zero (u v : ℝ) (y : Vec2) : mkCollarVec4 u v y 0 = u := rfl
@[simp] lemma mkCollarVec4_one (u v : ℝ) (y : Vec2) : mkCollarVec4 u v y 1 = v := rfl
@[simp] lemma mkCollarVec4_two (u v : ℝ) (y : Vec2) : mkCollarVec4 u v y 2 = y 0 := rfl
@[simp] lemma mkCollarVec4_three (u v : ℝ) (y : Vec2) : mkCollarVec4 u v y 3 = y 1 := rfl

@[simp] lemma angProj4_mkCollarVec4 (u v : ℝ) (y : Vec2) :
    angProj4 (mkCollarVec4 u v y) = y := by
  ext A; fin_cases A <;> rfl

@[simp] lemma mkCollarVec4_eta (z : Vec4) :
    mkCollarVec4 (z 0) (z 1) (angProj4 z) = z := by
  ext μ; fin_cases μ <;> rfl

lemma contDiff_angProj4 : ContDiff ℝ (⊤ : ℕ∞) angProj4 := by
  have hlin : angProj4 = fun z : Vec4 =>
      z 2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      z 3 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext z A; fin_cases A <;> simp [angProj4]
  rw [hlin]
  exact (((EuclideanSpace.proj (2 : Fin 4) : _ →L[ℝ] ℝ).contDiff.smul contDiff_const).add
    ((EuclideanSpace.proj (3 : Fin 4) : _ →L[ℝ] ℝ).contDiff.smul contDiff_const))

lemma continuous_angProj4 : Continuous angProj4 :=
  contDiff_angProj4.continuous

lemma contDiff_uvProj4 : ContDiff ℝ (⊤ : ℕ∞) uvProj4 := by
  have hlin : uvProj4 = fun z : Vec4 =>
      z 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      z 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext z A; fin_cases A <;> simp [uvProj4]
  rw [hlin]
  exact (((EuclideanSpace.proj (0 : Fin 4) : _ →L[ℝ] ℝ).contDiff.smul contDiff_const).add
    ((EuclideanSpace.proj (1 : Fin 4) : _ →L[ℝ] ℝ).contDiff.smul contDiff_const))

lemma contDiff_mkCollarVec4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × Vec2 => mkCollarVec4 p.1 p.2.1 p.2.2) := by
  have hlin : (fun p : ℝ × ℝ × Vec2 => mkCollarVec4 p.1 p.2.1 p.2.2) = fun p =>
      p.1 • basisVec4 0 + p.2.1 • basisVec4 1 +
      p.2.2 0 • basisVec4 2 + p.2.2 1 • basisVec4 3 := by
    ext p μ; fin_cases μ <;> simp [mkCollarVec4, mkVec4, basisVec4_apply]
  rw [hlin]
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × Vec2 => p.1) := contDiff_fst
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × Vec2 => p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × Vec2 => p.2.2 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × Vec2 => p.2.2 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact (((h0.smul contDiff_const).add (h1.smul contDiff_const)).add
    (h2.smul contDiff_const)).add (h3.smul contDiff_const)

section CollarChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
  {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]
  {h_S2 : PseudoRiemannianMetric I₂ S2}

/-- Local 4D coordinate chart `(u, v, y⁰, y¹)` on `H.collarSet ∩ H.ϑ_coord ⁻¹' (H.e_chart i).source`
induced by the `i`-th sphere chart `H.e_chart i` on `S2`. -/
def collarChart4 (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    OpenPartialHomeomorph M Vec4 where
  toFun q := mkCollarVec4 (H.u_coord q) (H.v_coord q) (H.e_chart i (H.ϑ_coord q))
  invFun z := H.Φ (z 0) (z 1) ((H.e_chart i).symm (angProj4 z))
  source := {q ∈ H.collarSet | H.ϑ_coord q ∈ (H.e_chart i).source}
  target := {z : Vec4 |
    z 0 ∈ Set.Ioo H.u_min H.u_f ∧
    z 1 ∈ Set.Ioo (-H.δ₀) 0 ∧
    angProj4 z ∈ (H.e_chart i).target}
  map_source' := by
    rintro q ⟨hq_col, hq_ϑ⟩
    obtain ⟨hu, hv, _⟩ := H.hΦ_right_inv q hq_col
    refine ⟨hu, hv, ?_⟩
    simp [(H.e_chart i).map_source hq_ϑ]
  map_target' := by
    rintro z ⟨hz0, hz1, hzy⟩
    have hmem := H.hΦ_mem (z 0) hz0 (z 1) hz1 ((H.e_chart i).symm (angProj4 z))
    have hleft := H.hΦ_left_inv (z 0) hz0 (z 1) hz1 ((H.e_chart i).symm (angProj4 z))
    refine ⟨hmem, ?_⟩
    rw [hleft.2.2]
    exact (H.e_chart i).map_target hzy
  left_inv' := by
    rintro q ⟨hq_col, hq_ϑ⟩
    dsimp
    rw [angProj4_mkCollarVec4, (H.e_chart i).left_inv hq_ϑ]
    exact (H.hΦ_right_inv q hq_col).2.2
  right_inv' := by
    rintro z ⟨hz0, hz1, hzy⟩
    dsimp
    have hleft := H.hΦ_left_inv (z 0) hz0 (z 1) hz1 ((H.e_chart i).symm (angProj4 z))
    rw [hleft.1, hleft.2.1, hleft.2.2, (H.e_chart i).right_inv hzy, mkCollarVec4_eta]
  open_source := by
    have hcont : ContinuousOn H.ϑ_coord H.collarSet := H.hϑ_smooth.continuousOn
    exact hcont.isOpen_inter_preimage H.hcollar_open (H.e_chart i).open_source
  open_target := by
    have h0 : IsOpen {z : Vec4 | z 0 ∈ Set.Ioo H.u_min H.u_f} :=
      isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4) : _ →L[ℝ] ℝ).continuous
    have h1 : IsOpen {z : Vec4 | z 1 ∈ Set.Ioo (-H.δ₀) 0} :=
      isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 4) : _ →L[ℝ] ℝ).continuous
    have h2 : IsOpen {z : Vec4 | angProj4 z ∈ (H.e_chart i).target} :=
      (H.e_chart i).open_target.preimage continuous_angProj4
    exact h0.inter (h1.inter h2)
  continuousOn_toFun := by
    intro q ⟨hq_col, hq_ϑ⟩
    have hcol_nhds : H.collarSet ∈ 𝓝 q := H.hcollar_open.mem_nhds hq_col
    have hu : ContinuousAt H.u_coord q := H.hu_smooth.continuousOn.continuousAt hcol_nhds
    have hv : ContinuousAt H.v_coord q := H.hv_smooth.continuousOn.continuousAt hcol_nhds
    have hϑ : ContinuousAt H.ϑ_coord q := H.hϑ_smooth.continuousOn.continuousAt hcol_nhds
    have he : ContinuousAt (H.e_chart i) (H.ϑ_coord q) :=
      (H.e_chart i).continuousOn.continuousAt ((H.e_chart i).open_source.mem_nhds hq_ϑ)
    have hcomb : ContinuousAt
        (fun q' => (H.u_coord q', (H.v_coord q', H.e_chart i (H.ϑ_coord q')))) q :=
      hu.prodMk (hv.prodMk (he.comp hϑ))
    exact (contDiff_mkCollarVec4.continuous.continuousAt.comp hcomb).continuousWithinAt
  continuousOn_invFun := by
    intro z ⟨hz0, hz1, hzy⟩
    let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0}
    have hU_uv_open : IsOpen U_uv :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
    have huv_mem : uvProj4 z ∈ U_uv := ⟨hz0, hz1⟩
    have he_symm : ContinuousAt (H.e_chart i).symm (angProj4 z) :=
      (H.e_chart i).continuousOn_symm.continuousAt ((H.e_chart i).open_target.mem_nhds hzy)
    have hpair : ContinuousAt
        (fun z' : Vec4 => (uvProj4 z', (H.e_chart i).symm (angProj4 z'))) z :=
      (contDiff_uvProj4.continuous.continuousAt).prodMk
        (he_symm.comp continuous_angProj4.continuousAt)
    have hΦ_at : ContinuousAt (fun p : Vec2 × S2 => H.Φ (p.1 0) (p.1 1) p.2)
        (uvProj4 z, (H.e_chart i).symm (angProj4 z)) :=
      H.hΦ_smooth.continuousOn.continuousAt
        ((hU_uv_open.prod isOpen_univ).mem_nhds ⟨huv_mem, trivial⟩)
    have hcomp : ContinuousAt ((fun p : Vec2 × S2 => H.Φ (p.1 0) (p.1 1) p.2) ∘ (fun z' : Vec4 => (uvProj4 z', (H.e_chart i).symm (angProj4 z')))) z :=
      ContinuousAt.comp hΦ_at hpair
    exact hcomp.continuousWithinAt

lemma collarChart4_mem_maximalAtlas
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    collarChart4 H i ∈ IsManifold.maximalAtlas I₄ ∞ M := by
  let c := collarChart4 H i
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c ?_ ?_
  · intro q ⟨hq_col, hq_ϑ⟩
    have hcol_nhds : H.collarSet ∈ 𝓝 q := H.hcollar_open.mem_nhds hq_col
    have hu : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ H.u_coord q := H.hu_smooth.contMDiffAt hcol_nhds
    have hv : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ H.v_coord q := H.hv_smooth.contMDiffAt hcol_nhds
    have hϑ : ContMDiffAt I₄ I₂ ∞ H.ϑ_coord q := H.hϑ_smooth.contMDiffAt hcol_nhds
    have he : ContMDiffAt I₂ I₂ ∞ (H.e_chart i) (H.ϑ_coord q) :=
      contMDiffAt_of_mem_maximalAtlas (H.he_chart_atlas i) hq_ϑ
    have hy : ContMDiffAt I₄ I₂ ∞ (fun q' => H.e_chart i (H.ϑ_coord q')) q := he.comp q hϑ
    have h0 : ContMDiffAt I₄ I₄ ∞ (fun q' => H.u_coord q' • basisVec4 0) q :=
      hu.smul contMDiffAt_const
    have h1 : ContMDiffAt I₄ I₄ ∞ (fun q' => H.v_coord q' • basisVec4 1) q :=
      hv.smul contMDiffAt_const
    have hy0 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q' => H.e_chart i (H.ϑ_coord q') 0) q :=
      ((EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt).comp q hy
    have hy1 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q' => H.e_chart i (H.ϑ_coord q') 1) q :=
      ((EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt).comp q hy
    have h2 : ContMDiffAt I₄ I₄ ∞ (fun q' => H.e_chart i (H.ϑ_coord q') 0 • basisVec4 2) q :=
      hy0.smul contMDiffAt_const
    have h3 : ContMDiffAt I₄ I₄ ∞ (fun q' => H.e_chart i (H.ϑ_coord q') 1 • basisVec4 3) q :=
      hy1.smul contMDiffAt_const
    have hsum := ((h0.add h1).add h2).add h3
    have heq : (c : M → Vec4) = fun q' =>
        H.u_coord q' • basisVec4 0 + H.v_coord q' • basisVec4 1 +
        H.e_chart i (H.ϑ_coord q') 0 • basisVec4 2 +
        H.e_chart i (H.ϑ_coord q') 1 • basisVec4 3 := by
      ext q' μ; fin_cases μ <;> simp [c, collarChart4, mkCollarVec4, mkVec4, basisVec4_apply]
    rw [heq]
    exact hsum.contMDiffWithinAt
  · intro z ⟨hz0, hz1, hzy⟩
    let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0}
    have hU_uv_open : IsOpen U_uv :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
    have huv_mem : uvProj4 z ∈ U_uv := ⟨hz0, hz1⟩
    have huv_cm : ContMDiffAt I₄ I₂ ∞ uvProj4 z :=
      contDiff_uvProj4.contMDiff.contMDiffAt
    have hang_cm : ContMDiffAt I₄ I₂ ∞ angProj4 z :=
      contDiff_angProj4.contMDiff.contMDiffAt
    have hsymm_cm : ContMDiffAt I₂ I₂ ∞ (H.e_chart i).symm (angProj4 z) :=
      contMDiffAt_symm_of_mem_maximalAtlas (H.he_chart_atlas i) hzy
    have hpair_cm : ContMDiffAt I₄ (ModelWithCorners.prod (𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2))) ∞
        (fun z' : Vec4 => (uvProj4 z', (H.e_chart i).symm (angProj4 z'))) z :=
      huv_cm.prodMk (hsymm_cm.comp z hang_cm)
    have hΦ_cm : ContMDiffAt (ModelWithCorners.prod (𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2))) I₄ ∞
        (fun p : Vec2 × S2 => H.Φ (p.1 0) (p.1 1) p.2)
        (uvProj4 z, (H.e_chart i).symm (angProj4 z)) :=
      H.hΦ_smooth.contMDiffAt ((hU_uv_open.prod isOpen_univ).mem_nhds ⟨huv_mem, trivial⟩)
    exact (hΦ_cm.comp z hpair_cm).contMDiffWithinAt

/-! ## Section 2: Identification of Coordinate Basis Fields and Metric Matrix -/

lemma collarChart4_mem_source_of_Φ
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f) (hv : v ∈ Set.Ioo (-H.δ₀) 0)
    (hϑ : ϑ ∈ (H.e_chart i).source) :
    H.Φ u v ϑ ∈ (collarChart4 H i).source := by
  refine ⟨H.hΦ_mem u hu v hv ϑ, ?_⟩
  rw [(H.hΦ_left_inv u hu v hv ϑ).2.2]
  exact hϑ

lemma collarChart4_apply_Φ
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f) (hv : v ∈ Set.Ioo (-H.δ₀) 0) :
    collarChart4 H i (H.Φ u v ϑ) = mkCollarVec4 u v (H.e_chart i ϑ) := by
  obtain ⟨h1, h2, h3⟩ := H.hΦ_left_inv u hu v hv ϑ
  simp [collarChart4, h1, h2, h3]

lemma e_chart_mdifferentiable
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    (H.e_chart i).MDifferentiable I₂ I₂ :=
  ⟨fun q hq => (contMDiffAt_of_mem_maximalAtlas (H.he_chart_atlas i) hq).mdifferentiableAt
      (by simp) |>.mdifferentiableWithinAt,
   fun y hy => (contMDiffAt_symm_of_mem_maximalAtlas (H.he_chart_atlas i) hy).mdifferentiableAt
      (by simp) |>.mdifferentiableWithinAt⟩

lemma mfderiv_e_chart_symm_apply
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {ϑ : S2} (hϑ : ϑ ∈ (H.e_chart i).source) (v : TangentSpace I₂ ϑ) :
    mfderiv I₂ I₂ (H.e_chart i).symm (H.e_chart i ϑ) (mfderiv I₂ I₂ (H.e_chart i) ϑ v) = v := by
  have h := congrArg (fun L => L v) ((e_chart_mdifferentiable H i).symm_comp_deriv hϑ)
  exact h

lemma mfderiv_e_chart_apply_symm
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {y : Vec2} (hy : y ∈ (H.e_chart i).target) (w : TangentSpace I₂ y) :
    mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y) (mfderiv I₂ I₂ (H.e_chart i).symm y w) = w := by
  have h := congrArg (fun L => L w) ((e_chart_mdifferentiable H i).comp_symm_deriv hy)
  exact h

private lemma curveVelocity_eq_atlasField_of_chart_ray
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {σ : ℝ → M} {t₀ : ℝ} {w : Vec4}
    (hσ_mem : σ t₀ ∈ c.source)
    (hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ σ t₀)
    (hray : (fun t => c (σ t)) =ᶠ[𝓝 t₀] fun t => c (σ t₀) + (t - t₀) • w) :
    curveVelocity (I := I₄) σ t₀ = AtlasChart.field c w (σ t₀) := by
  have hc_md : MDifferentiableAt I₄ I₄ c (σ t₀) :=
    (contMDiffAt_of_mem_maximalAtlas hc hσ_mem).mdifferentiableAt (by simp)
  have hpush_vel : mfderiv I₄ I₄ c (σ t₀) (curveVelocity (I := I₄) σ t₀) = w := by
    unfold curveVelocity
    let one_t : TangentSpace 𝓘(ℝ, ℝ) t₀ := (1 : ℝ)
    have hcomp := mfderiv_comp t₀ hc_md hσ_md
    have happ := congrArg (fun L => L one_t) hcomp
    change mfderiv 𝓘(ℝ, ℝ) I₄ (c ∘ σ) t₀ one_t =
      mfderiv I₄ I₄ c (σ t₀) (mfderiv 𝓘(ℝ, ℝ) I₄ σ t₀ (1 : ℝ)) at happ
    rw [← happ]
    have hray' : (c ∘ σ) =ᶠ[𝓝 t₀] fun t => c (σ t₀) + (t - t₀) • w := hray
    rw [hray'.mfderiv_eq, mfderiv_eq_fderiv]
    have hfd : HasFDerivAt (fun t : ℝ => c (σ t₀) + (t - t₀) • w)
        (ContinuousLinearMap.toSpanSingleton ℝ w) t₀ := by
      simpa using (((hasDerivAt_id t₀).sub_const t₀).smul_const w).hasFDerivAt.const_add (c (σ t₀))
    change fderiv ℝ (fun t : ℝ => c (σ t₀) + (t - t₀) • w) t₀ (1 : ℝ) = w
    rw [hfd.fderiv]
    simp
  have hpush_fld : mfderiv I₄ I₄ c (σ t₀) (AtlasChart.field c w (σ t₀)) = w :=
    AtlasChart.push_field c hc w hσ_mem
  exact (AtlasChart.deriv_invertible c hc hσ_mem).injective (hpush_vel.trans hpush_fld.symm)

lemma collarChart4_field_zero
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f) (hv : v ∈ Set.Ioo (-H.δ₀) 0)
    (hϑ : ϑ ∈ (H.e_chart i).source) :
    AtlasChart.field (collarChart4 H i) (basisVec4 0) (H.Φ u v ϑ) =
      curveVelocity (I := I₄) (fun s => H.Φ s v ϑ) u := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  have hq : H.Φ u v ϑ ∈ c.source := collarChart4_mem_source_of_Φ H i hu hv hϑ
  let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0}
  have hU_uv_open : IsOpen U_uv :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
  have hcurve_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun s : ℝ => H.Φ s v ϑ) u := by
    let p_map : ℝ → Vec2 × S2 := fun s =>
      (s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
       v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ϑ)
    have hp_cm : ContMDiffAt 𝓘(ℝ, ℝ) (ModelWithCorners.prod (𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2))) ∞ p_map u := by
      refine ContMDiffAt.prodMk ?_ contMDiffAt_const
      exact ((contDiff_id.smul contDiff_const).add contDiff_const).contMDiff.contMDiffAt
    have hp_mem : p_map u ∈ U_uv ×ˢ Set.univ := by
      refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp [p_map, hu, hv]
    have hΦ_at := H.hΦ_smooth.contMDiffAt ((hU_uv_open.prod isOpen_univ).mem_nhds hp_mem)
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞
        (fun s : ℝ => H.Φ ((p_map s).1 0) ((p_map s).1 1) (p_map s).2) u := hΦ_at.comp u hp_cm
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [p_map])
  symm
  refine curveVelocity_eq_atlasField_of_chart_ray c hc hq (hcurve_cm.mdifferentiableAt (by simp)) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
  rw [collarChart4_apply_Φ H i hs hv, collarChart4_apply_Φ H i hu hv]
  ext μ; fin_cases μ <;> simp [mkCollarVec4, mkVec4, basisVec4_apply]

lemma collarChart4_field_one
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f) (hv : v ∈ Set.Ioo (-H.δ₀) 0)
    (hϑ : ϑ ∈ (H.e_chart i).source) :
    AtlasChart.field (collarChart4 H i) (basisVec4 1) (H.Φ u v ϑ) =
      curveVelocity (I := I₄) (fun s => H.Φ u s ϑ) v := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  have hq : H.Φ u v ϑ ∈ c.source := collarChart4_mem_source_of_Φ H i hu hv hϑ
  let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0}
  have hU_uv_open : IsOpen U_uv :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
  have hcurve_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun s : ℝ => H.Φ u s ϑ) v := by
    let p_map : ℝ → Vec2 × S2 := fun s =>
      (u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
       s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ϑ)
    have hp_cm : ContMDiffAt 𝓘(ℝ, ℝ) (ModelWithCorners.prod (𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2))) ∞ p_map v := by
      refine ContMDiffAt.prodMk ?_ contMDiffAt_const
      exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
    have hp_mem : p_map v ∈ U_uv ×ˢ Set.univ := by
      refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp [p_map, hu, hv]
    have hΦ_at := H.hΦ_smooth.contMDiffAt ((hU_uv_open.prod isOpen_univ).mem_nhds hp_mem)
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞
        (fun s : ℝ => H.Φ ((p_map s).1 0) ((p_map s).1 1) (p_map s).2) v := hΦ_at.comp v hp_cm
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [p_map])
  symm
  refine curveVelocity_eq_atlasField_of_chart_ray c hc hq (hcurve_cm.mdifferentiableAt (by simp)) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
  rw [collarChart4_apply_Φ H i hu hs, collarChart4_apply_Φ H i hu hv]
  ext μ; fin_cases μ <;> simp [mkCollarVec4, mkVec4, basisVec4_apply]

lemma collarChart4_field_ang
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f) (hv : v ∈ Set.Ioo (-H.δ₀) 0)
    (hϑ : ϑ ∈ (H.e_chart i).source) (A : Fin 2) :
    AtlasChart.field (collarChart4 H i) (basisVec4 (angIdx4 A)) (H.Φ u v ϑ) =
      mfderiv I₂ I₄ (fun z => H.Φ u v z) ϑ
        (mfderiv I₂ I₂ (H.e_chart i).symm (H.e_chart i ϑ)
          (EuclideanSpace.single A (1 : ℝ))) := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  let y := H.e_chart i ϑ
  have hy : y ∈ (H.e_chart i).target := (H.e_chart i).map_source hϑ
  let eA : Vec2 := EuclideanSpace.single A (1 : ℝ)
  let τ : ℝ → Vec2 := fun s => y + s • eA
  have hτ_cm : ContDiff ℝ (⊤ : ℕ∞) τ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hτ0 : τ 0 = y := by simp [τ]
  let σ_S2 : ℝ → S2 := fun s => (H.e_chart i).symm (τ s)
  have hσ_S2_0 : σ_S2 0 = ϑ := by
    dsimp [σ_S2]; rw [hτ0, (H.e_chart i).left_inv hϑ]
  have hsymm_cm : ContMDiffAt I₂ I₂ ∞ (H.e_chart i).symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (H.he_chart_atlas i) hy
  let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0}
  have hU_uv_open : IsOpen U_uv :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
  have hΦ_z_cm : ContMDiff I₂ I₄ ∞ (fun z : S2 => H.Φ u v z) := by
    intro z
    let uv0 : Vec2 :=
      u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have huv0 : uv0 ∈ U_uv := by
      refine ⟨?_, ?_⟩
      · simpa [uv0] using hu
      · simpa [uv0] using hv
    have hmem_prod : (uv0, z) ∈ U_uv ×ˢ Set.univ := ⟨huv0, trivial⟩
    have hΦ_at := H.hΦ_smooth.contMDiffAt ((hU_uv_open.prod isOpen_univ).mem_nhds hmem_prod)
    have hcomp : ContMDiffAt I₂ I₄ ∞ (fun w : S2 => H.Φ (uv0 0) (uv0 1) w) z :=
      hΦ_at.comp z (contMDiffAt_const.prodMk contMDiffAt_id)
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [uv0])
  let σ : ℝ → M := fun s => H.Φ u v (σ_S2 s)
  have hσ0 : σ 0 = H.Φ u v ϑ := by dsimp [σ]; rw [hσ_S2_0]
  have hσ_S2_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ σ_S2 0 := by
    have h1 : MDifferentiableAt I₂ I₂ (H.e_chart i).symm (τ 0) := by
      rw [hτ0]; exact hsymm_cm.mdifferentiableAt (by simp)
    exact h1.comp 0 (hτ_cm.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ σ 0 := by
    have h1 : MDifferentiableAt I₂ I₄ (fun z => H.Φ u v z) (σ_S2 0) :=
      (hΦ_z_cm (σ_S2 0)).mdifferentiableAt (by simp)
    exact h1.comp 0 hσ_S2_md
  have hq : σ 0 ∈ c.source := by
    rw [hσ0]; exact collarChart4_mem_source_of_Φ H i hu hv hϑ
  have hray : (fun s => c (σ s)) =ᶠ[𝓝 (0 : ℝ)] fun s => c (σ 0) + (s - 0) • basisVec4 (angIdx4 A) := by
    have hpre : τ ⁻¹' (H.e_chart i).target ∈ 𝓝 (0 : ℝ) :=
      hτ_cm.continuous.continuousAt (by rw [hτ0]; exact (H.e_chart i).open_target.mem_nhds hy)
    filter_upwards [hpre] with s hs
    have h0_eq : c (σ 0) = mkCollarVec4 u v y := by
      rw [hσ0, collarChart4_apply_Φ H i hu hv]
    have hs_eq : c (σ s) = mkCollarVec4 u v (τ s) := by
      dsimp [σ, σ_S2]
      rw [collarChart4_apply_Φ H i hu hv, (H.e_chart i).right_inv hs]
    rw [hs_eq, h0_eq]
    ext μ; fin_cases A <;> fin_cases μ <;>
      simp [τ, eA, angIdx4, mkCollarVec4, mkVec4, basisVec4_apply]
  have hvel_eq := curveVelocity_eq_atlasField_of_chart_ray c hc hq hσ_md hray
  rw [hσ0] at hvel_eq
  rw [← hvel_eq]
  unfold curveVelocity
  let one0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
  have hc1 : mfderiv 𝓘(ℝ, ℝ) I₄ σ 0 one0 =
      mfderiv I₂ I₄ (fun z => H.Φ u v z) (σ_S2 0) (mfderiv 𝓘(ℝ, ℝ) I₂ σ_S2 0 one0) := by
    have h := mfderiv_comp (0 : ℝ) ((hΦ_z_cm (σ_S2 0)).mdifferentiableAt (by simp)) hσ_S2_md
    exact congrArg (fun L => L one0) h
  have hc2 : mfderiv 𝓘(ℝ, ℝ) I₂ σ_S2 0 one0 =
      mfderiv I₂ I₂ (H.e_chart i).symm y eA := by
    have h1 : MDifferentiableAt I₂ I₂ (H.e_chart i).symm (τ 0) := by
      rw [hτ0]; exact hsymm_cm.mdifferentiableAt (by simp)
    have h := mfderiv_comp (0 : ℝ) h1 (hτ_cm.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    have happ := congrArg (fun L => L one0) h
    change mfderiv 𝓘(ℝ, ℝ) I₂ σ_S2 0 one0 =
      mfderiv I₂ I₂ (H.e_chart i).symm (τ 0) (mfderiv 𝓘(ℝ, ℝ) I₂ τ 0 one0) at happ
    have hτ_d : mfderiv 𝓘(ℝ, ℝ) I₂ τ 0 one0 = (eA : TangentSpace I₂ (τ 0)) := by
      rw [mfderiv_eq_fderiv]
      have hfd : HasFDerivAt τ (ContinuousLinearMap.toSpanSingleton ℝ eA) 0 := by
        simpa [τ] using (((hasDerivAt_id (0 : ℝ)).smul_const eA).hasFDerivAt).const_add y
      change fderiv ℝ τ 0 (1 : ℝ) = eA
      rw [hfd.fderiv]; simp
    rw [hτ_d] at happ
    rw [happ]
    have hmf_eq : (mfderiv I₂ I₂ (H.e_chart i).symm (τ 0) : Vec2 →L[ℝ] Vec2) =
        (mfderiv I₂ I₂ (H.e_chart i).symm y : Vec2 →L[ℝ] Vec2) := by rw [hτ0]
    exact congrArg (fun L : Vec2 →L[ℝ] Vec2 => L eA) hmf_eq
  rw [hc1, hc2]
  have hmf_congr : (mfderiv I₂ I₄ (fun z => H.Φ u v z) (σ_S2 0) : Vec2 →L[ℝ] Vec4) =
      (mfderiv I₂ I₄ (fun z => H.Φ u v z) ϑ : Vec2 →L[ℝ] Vec4) := by
    rw [hσ_S2_0]
  exact congrArg (fun L : Vec2 →L[ℝ] Vec4 => L (mfderiv I₂ I₂ (H.e_chart i).symm y eA)) hmf_congr

/-- Chart-level scalar & screen coefficients on `Vec4` for the `i`-th sphere chart of `H`. -/
def Ω_chart (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) : ℝ :=
  H.Ω_sq (z 0) (z 1) ((H.e_chart i).symm (angProj4 z))

def bv_chart (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) : Vec2 :=
  mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm (angProj4 z))
    (H.b_v (z 0) (z 1) ((H.e_chart i).symm (angProj4 z)))

def γ_chart (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (A B : Fin 2) : ℝ :=
  let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm (angProj4 z)
  H.γ_screen (z 0) (z 1) ((H.e_chart i).symm (angProj4 z))
    (dsymm (EuclideanSpace.single A (1 : ℝ)))
    (dsymm (EuclideanSpace.single B (1 : ℝ)))

/-- `4 × 4` symmetric matrix of the Theorem 4.35 `b_v dv` double-null metric
`g = -4 Ω_sq du dv + ∑_{A,B=0}^1 γ_{AB} (dy^A - b^A dv)(dy^B - b^B dv)` in `(u, v, y⁰, y¹)`
coordinates (`0 ↦ u`, `1 ↦ v`, `2 ↦ y⁰`, `3 ↦ y¹`). -/
def sphericalDoubleNullMat4
    (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) : Matrix (Fin 4) (Fin 4) ℝ :=
  let du : Fin 4 → ℝ := ![1, 0, 0, 0]
  let dv : Fin 4 → ℝ := ![0, 1, 0, 0]
  let dy0 : Fin 4 → ℝ := ![0, -b 0, 1, 0]
  let dy1 : Fin 4 → ℝ := ![0, -b 1, 0, 1]
  let dy : Fin 2 → Fin 4 → ℝ := fun A => if A = 0 then dy0 else dy1
  Matrix.of (fun μ ν =>
    -2 * Ω_sq * (du μ * dv ν + dv μ * du ν) +
      ∑ A : Fin 2, ∑ B : Fin 2, γ A B * dy A μ * dy B ν)

@[simp] lemma sphericalDoubleNullMat4_zero_zero (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) :
    sphericalDoubleNullMat4 Ω_sq γ b 0 0 = 0 := by
  simp [sphericalDoubleNullMat4, Fin.sum_univ_two]

@[simp] lemma sphericalDoubleNullMat4_zero_one (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) :
    sphericalDoubleNullMat4 Ω_sq γ b 0 1 = -2 * Ω_sq := by
  simp [sphericalDoubleNullMat4, Fin.sum_univ_two]

@[simp] lemma sphericalDoubleNullMat4_one_zero (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) :
    sphericalDoubleNullMat4 Ω_sq γ b 1 0 = -2 * Ω_sq := by
  simp [sphericalDoubleNullMat4, Fin.sum_univ_two]

@[simp] lemma sphericalDoubleNullMat4_zero_two (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) :
    sphericalDoubleNullMat4 Ω_sq γ b 0 2 = 0 := by
  simp [sphericalDoubleNullMat4, Fin.sum_univ_two]

@[simp] lemma sphericalDoubleNullMat4_zero_three (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) :
    sphericalDoubleNullMat4 Ω_sq γ b 0 3 = 0 := by
  simp [sphericalDoubleNullMat4, Fin.sum_univ_two]

@[simp] lemma sphericalDoubleNullMat4_two_zero (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) :
    sphericalDoubleNullMat4 Ω_sq γ b 2 0 = 0 := by
  simp [sphericalDoubleNullMat4, Fin.sum_univ_two]

@[simp] lemma sphericalDoubleNullMat4_three_zero (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) :
    sphericalDoubleNullMat4 Ω_sq γ b 3 0 = 0 := by
  simp [sphericalDoubleNullMat4, Fin.sum_univ_two]

lemma sphericalDoubleNullMat4_ang (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) (A B : Fin 2) :
    sphericalDoubleNullMat4 Ω_sq γ b (angIdx4 A) (angIdx4 B) = γ A B := by
  fin_cases A <;> fin_cases B <;> simp [sphericalDoubleNullMat4, angIdx4, Fin.sum_univ_two]

lemma sphericalDoubleNullMat4_one_ang (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) (B : Fin 2) :
    sphericalDoubleNullMat4 Ω_sq γ b 1 (angIdx4 B) = -∑ A : Fin 2, γ A B * b A := by
  fin_cases B <;> (simp [sphericalDoubleNullMat4, angIdx4, Fin.sum_univ_two]; try ring)

lemma sphericalDoubleNullMat4_ang_one (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) (A : Fin 2) :
    sphericalDoubleNullMat4 Ω_sq γ b (angIdx4 A) 1 = -∑ B : Fin 2, γ A B * b B := by
  fin_cases A <;> (simp [sphericalDoubleNullMat4, angIdx4, Fin.sum_univ_two]; try ring)

lemma sphericalDoubleNullMat4_one_one (Ω_sq : ℝ) (γ : Fin 2 → Fin 2 → ℝ) (b : Vec2) :
    sphericalDoubleNullMat4 Ω_sq γ b 1 1 =
      ∑ A : Fin 2, ∑ B : Fin 2, γ A B * b A * b B := by
  simp [sphericalDoubleNullMat4, Fin.sum_univ_two]

lemma γ_chart_symm (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (z : Vec4) (A B : Fin 2) :
    γ_chart H i z A B = γ_chart H i z B A :=
  H.hγ_symm _ _ _ _ _

/-- Exact coordinate metric formula in `collarChart4 H i`:
`metricInChart4 g (collarChart4 H i) z = sphericalDoubleNullMat4 (Ω_chart z) (γ_chart z) (bv_chart z)`. -/
theorem metricInChart4_collarChart4
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) (μ ν : Fin 4) :
    metricInChart4 g.toPseudoRiemannianMetric (collarChart4 H i) z μ ν =
      sphericalDoubleNullMat4 (Ω_chart H i z) (γ_chart H i z) (bv_chart H i z) μ ν := by
  rcases hz with ⟨hz0, hz1, hzy⟩
  let u := z 0
  let v := z 1
  let y := angProj4 z
  let ϑ := (H.e_chart i).symm y
  have hϑ_src : ϑ ∈ (H.e_chart i).source := (H.e_chart i).map_target hzy
  have hy_eq : H.e_chart i ϑ = y := (H.e_chart i).right_inv hzy
  let c := collarChart4 H i
  have hsymm_q : c.symm z = H.Φ u v ϑ := rfl
  have hf0 : AtlasChart.field c (basisVec4 0) (H.Φ u v ϑ) =
      curveVelocity (I := I₄) (fun s => H.Φ s v ϑ) u :=
    collarChart4_field_zero H i hz0 hz1 hϑ_src
  have hf1 : AtlasChart.field c (basisVec4 1) (H.Φ u v ϑ) =
      curveVelocity (I := I₄) (fun s => H.Φ u s ϑ) v :=
    collarChart4_field_one H i hz0 hz1 hϑ_src
  let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm y
  let ι_tan := mfderiv I₂ I₄ (fun w => H.Φ u v w) ϑ
  have hf_ang : ∀ A : Fin 2,
      AtlasChart.field c (basisVec4 (angIdx4 A)) (H.Φ u v ϑ) =
        ι_tan (dsymm (EuclideanSpace.single A (1 : ℝ))) := by
    intro A
    have h := collarChart4_field_ang H i hz0 hz1 hϑ_src A
    rwa [hy_eq] at h
  have hbv_decomp : H.b_v u v ϑ =
      (bv_chart H i z 0) • dsymm (EuclideanSpace.single 0 (1 : ℝ)) +
      (bv_chart H i z 1) • dsymm (EuclideanSpace.single 1 (1 : ℝ)) := by
    have hinv_comp : dsymm (bv_chart H i z) = H.b_v u v ϑ := by
      have h := mfderiv_e_chart_symm_apply H i hϑ_src (H.b_v u v ϑ)
      have hmf_eq : (mfderiv I₂ I₂ (H.e_chart i).symm (H.e_chart i ϑ) : Vec2 →L[ℝ] Vec2) =
          (dsymm : Vec2 →L[ℝ] Vec2) := by
        dsimp [dsymm]; rw [hy_eq]
      exact (congrArg (fun L : Vec2 →L[ℝ] Vec2 => L (bv_chart H i z)) hmf_eq.symm).trans h
    have hvec2 : bv_chart H i z =
        (bv_chart H i z 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (bv_chart H i z 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext A; fin_cases A <;> simp
    calc
      H.b_v u v ϑ = dsymm (bv_chart H i z) := hinv_comp.symm
      _ = (bv_chart H i z 0) • dsymm (EuclideanSpace.single 0 (1 : ℝ)) +
          (bv_chart H i z 1) • dsymm (EuclideanSpace.single 1 (1 : ℝ)) := by
        conv_lhs => rw [hvec2]
        simp [map_add, map_smul]
  obtain ⟨hLL, hdu2, hLdu, h_orth, h_scr, _, _⟩ := H.hmetric u hz0 v hz1 ϑ
  let du_vec := curveVelocity (I := I₄) (fun s => H.Φ s v ϑ) u
  let dv_vec := curveVelocity (I := I₄) (fun s => H.Φ u s ϑ) v
  let w0 := dsymm (EuclideanSpace.single 0 (1 : ℝ))
  let w1 := dsymm (EuclideanSpace.single 1 (1 : ℝ))
  let b0 := bv_chart H i z 0
  let b1 := bv_chart H i z 1
  have hdv_eq : dv_vec = (dv_vec + ι_tan (H.b_v u v ϑ)) - b0 • ι_tan w0 - b1 • ι_tan w1 := by
    rw [hbv_decomp, map_add, map_smul, map_smul]
    abel
  have hf2 : AtlasChart.field c (basisVec4 2) (H.Φ u v ϑ) = ι_tan w0 := hf_ang 0
  have hf3 : AtlasChart.field c (basisVec4 3) (H.Φ u v ϑ) = ι_tan w1 := hf_ang 1
  have hγ00 : γ_chart H i z 0 0 = H.γ_screen u v ϑ w0 w0 := rfl
  have hγ01 : γ_chart H i z 0 1 = H.γ_screen u v ϑ w0 w1 := rfl
  have hγ10 : γ_chart H i z 1 0 = H.γ_screen u v ϑ w1 w0 := rfl
  have hγ11 : γ_chart H i z 1 1 = H.γ_screen u v ϑ w1 w1 := rfl
  have hL_du_sym : g.form (H.Φ u v ϑ) du_vec (dv_vec + ι_tan (H.b_v u v ϑ)) = -2 * H.Ω_sq u v ϑ := by
    rw [g.symmetric]; exact hLdu
  have horth_L0 : g.form (H.Φ u v ϑ) (dv_vec + ι_tan (H.b_v u v ϑ)) (ι_tan w0) = 0 := (h_orth w0).1
  have horth_L1 : g.form (H.Φ u v ϑ) (dv_vec + ι_tan (H.b_v u v ϑ)) (ι_tan w1) = 0 := (h_orth w1).1
  have horth_0L : g.form (H.Φ u v ϑ) (ι_tan w0) (dv_vec + ι_tan (H.b_v u v ϑ)) = 0 := by
    rw [g.symmetric]; exact horth_L0
  have horth_1L : g.form (H.Φ u v ϑ) (ι_tan w1) (dv_vec + ι_tan (H.b_v u v ϑ)) = 0 := by
    rw [g.symmetric]; exact horth_L1
  have horth_u0 : g.form (H.Φ u v ϑ) du_vec (ι_tan w0) = 0 := (h_orth w0).2
  have horth_u1 : g.form (H.Φ u v ϑ) du_vec (ι_tan w1) = 0 := (h_orth w1).2
  have horth_0u : g.form (H.Φ u v ϑ) (ι_tan w0) du_vec = 0 := by rw [g.symmetric]; exact horth_u0
  have horth_1u : g.form (H.Φ u v ϑ) (ι_tan w1) du_vec = 0 := by rw [g.symmetric]; exact horth_u1
  have hf0' : AtlasChart.field c (basisVec4 0) (H.Φ u v ϑ) = du_vec := hf0
  have hf1' : AtlasChart.field c (basisVec4 1) (H.Φ u v ϑ) = dv_vec := hf1
  have h_scr' : ∀ a b : TangentSpace I₂ ϑ,
      g.form (H.Φ u v ϑ) (ι_tan a) (ι_tan b) = H.γ_screen u v ϑ a b := h_scr
  have hLL' : g.form (H.Φ u v ϑ) (dv_vec + ι_tan (H.b_v u v ϑ))
      (dv_vec + ι_tan (H.b_v u v ϑ)) = 0 := hLL
  have hLdu' : g.form (H.Φ u v ϑ) (dv_vec + ι_tan (H.b_v u v ϑ)) du_vec =
      -2 * H.Ω_sq u v ϑ := hLdu
  have hdu2' : g.form (H.Φ u v ϑ) du_vec du_vec = 0 := hdu2
  change g.form (c.symm z) (AtlasChart.field c (basisVec4 μ) (c.symm z))
      (AtlasChart.field c (basisVec4 ν) (c.symm z)) = _
  rw [hsymm_q]
  fin_cases μ <;> fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one,
      show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
      show (⟨3, by decide⟩ : Fin 4) = 3 from rfl,
      hf0', hf1', hf2, hf3, sphericalDoubleNullMat4_zero_zero,
      sphericalDoubleNullMat4_zero_one, sphericalDoubleNullMat4_one_zero,
      sphericalDoubleNullMat4_zero_two, sphericalDoubleNullMat4_zero_three,
      sphericalDoubleNullMat4_two_zero, sphericalDoubleNullMat4_three_zero]
    try exact hdu2'
    try exact horth_u0
    try exact horth_u1
    try exact horth_0u
    try exact horth_1u
    try (rw [h_scr', show (2 : Fin 4) = angIdx4 0 from rfl,
      sphericalDoubleNullMat4_ang, ← hγ00])
    try (rw [h_scr', show (2 : Fin 4) = angIdx4 0 from rfl,
      show (3 : Fin 4) = angIdx4 1 from rfl, sphericalDoubleNullMat4_ang, ← hγ01])
    try (rw [h_scr', show (3 : Fin 4) = angIdx4 1 from rfl,
      show (2 : Fin 4) = angIdx4 0 from rfl, sphericalDoubleNullMat4_ang, ← hγ10])
    try (rw [h_scr', show (3 : Fin 4) = angIdx4 1 from rfl,
      sphericalDoubleNullMat4_ang, ← hγ11])
    try (
      rw [hdv_eq]
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        hLL', hLdu', hL_du_sym, horth_L0, horth_L1, horth_0L, horth_1L,
        horth_u0, horth_u1, horth_0u, horth_1u, h_scr',
        ← hγ00, ← hγ01, ← hγ10, ← hγ11,
        sphericalDoubleNullMat4_one_one,
        show (2 : Fin 4) = angIdx4 0 from rfl,
        show (3 : Fin 4) = angIdx4 1 from rfl,
        sphericalDoubleNullMat4_one_ang, sphericalDoubleNullMat4_ang_one,
        Fin.sum_univ_two, Ω_chart]
      dsimp [u, v, y, ϑ, b0, b1]
      ring)

/-! ## Section 3: Positivity, Cramer Inversion, and Smoothness of `Ω_chart`, `γ_chart`, `bv_chart` -/

lemma Ω_chart_pos (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) :
    0 < Ω_chart H i z :=
  H.hΩ_pos (z 0) hz.1 (z 1) hz.2.1 _

lemma γ_chart_zero_zero_pos (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) :
    0 < γ_chart H i z 0 0 := by
  rcases hz with ⟨hz0, hz1, hzy⟩
  refine H.hγ_pos (z 0) hz0 (z 1) hz1 _ _ ?_
  intro h0
  have happ := mfderiv_e_chart_apply_symm H i hzy (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hzero : (mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm (angProj4 z)) : Vec2 →L[ℝ] Vec2) 0 = 0 :=
    map_zero _
  have happ' : (0 : Vec2) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [← hzero, ← h0]; exact happ
  have h1 : (0 : ℝ) = 1 := by
    simpa using congrArg (fun v : Vec2 => v 0) happ'
  norm_num at h1

lemma γ_chart_det_pos (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) :
    0 < γ_chart H i z 0 0 * γ_chart H i z 1 1 - (γ_chart H i z 0 1) ^ 2 := by
  have h00 : 0 < γ_chart H i z 0 0 := γ_chart_zero_zero_pos H i hz
  rcases hz with ⟨hz0, hz1, hzy⟩
  let y := angProj4 z
  let ϑ := (H.e_chart i).symm y
  let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm y
  let w0 := dsymm (EuclideanSpace.single 0 (1 : ℝ))
  let w1 := dsymm (EuclideanSpace.single 1 (1 : ℝ))
  let w := (γ_chart H i z 0 1) • w0 - (γ_chart H i z 0 0) • w1
  have hw_ne : w ≠ 0 := by
    intro hw0
    let L_e : Vec2 →L[ℝ] Vec2 := mfderiv I₂ I₂ (H.e_chart i) ϑ
    have ha0 : L_e w0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
      mfderiv_e_chart_apply_symm H i hzy (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have ha1 : L_e w1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      mfderiv_e_chart_apply_symm H i hzy (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hpush : L_e w =
        (γ_chart H i z 0 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        (γ_chart H i z 0 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      change L_e (γ_chart H i z 0 1 • w0 - γ_chart H i z 0 0 • w1) = _
      rw [map_sub, map_smul, map_smul, ha0, ha1]
    have hw0' : L_e w = 0 := by
      have : (w : Vec2) = 0 := hw0
      rw [this, map_zero]
    rw [hw0'] at hpush
    have hcoord1 := congrArg (fun v : Vec2 => v 1) hpush
    simp at hcoord1
    linarith
  have hw_pos : 0 < H.γ_screen (z 0) (z 1) ϑ w w := H.hγ_pos (z 0) hz0 (z 1) hz1 ϑ w hw_ne
  have h00_eq : H.γ_screen (z 0) (z 1) ϑ w0 w0 = γ_chart H i z 0 0 := rfl
  have h01_eq : H.γ_screen (z 0) (z 1) ϑ w0 w1 = γ_chart H i z 0 1 := rfl
  have h11_eq : H.γ_screen (z 0) (z 1) ϑ w1 w1 = γ_chart H i z 1 1 := rfl
  have hsym10 : H.γ_screen (z 0) (z 1) ϑ w1 w0 = γ_chart H i z 0 1 := by
    rw [H.hγ_symm]; rfl
  have hexpand : H.γ_screen (z 0) (z 1) ϑ w w =
      γ_chart H i z 0 0 * (γ_chart H i z 0 0 * γ_chart H i z 1 1 - (γ_chart H i z 0 1) ^ 2) := by
    dsimp [w]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      h00_eq, h01_eq, h11_eq, hsym10]
    ring
  rw [hexpand] at hw_pos
  exact pos_of_mul_pos_right hw_pos h00.le

lemma contDiffAt_Ω_chart (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Ω_chart H i) z := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  have hev : Ω_chart H i =ᶠ[𝓝 z]
      fun w => -(1 / 2 : ℝ) * metricInChart4 g.toPseudoRiemannianMetric c w 0 1 := by
    filter_upwards [c.open_target.mem_nhds hz] with w hw
    rw [metricInChart4_collarChart4 H i hw 0 1, sphericalDoubleNullMat4_zero_one]
    ring
  exact (contDiffAt_const.mul
    (metricInChart4_contDiffAt g.toPseudoRiemannianMetric c hc 0 1 hz)).congr_of_eventuallyEq hev

lemma contDiffAt_γ_chart (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (A B : Fin 2) {z : Vec4} (hz : z ∈ (collarChart4 H i).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => γ_chart H i w A B) z := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  have hev : (fun w => γ_chart H i w A B) =ᶠ[𝓝 z]
      fun w => metricInChart4 g.toPseudoRiemannianMetric c w (angIdx4 A) (angIdx4 B) := by
    filter_upwards [c.open_target.mem_nhds hz] with w hw
    rw [metricInChart4_collarChart4 H i hw (angIdx4 A) (angIdx4 B), sphericalDoubleNullMat4_ang]
  exact (metricInChart4_contDiffAt g.toPseudoRiemannianMetric c hc (angIdx4 A) (angIdx4 B) hz).congr_of_eventuallyEq hev

lemma contDiffAt_bv_chart_coord (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    (A : Fin 2) {z : Vec4} (hz : z ∈ (collarChart4 H i).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => bv_chart H i w A) z := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  let g12 : Vec4 → ℝ := fun w => metricInChart4 g.toPseudoRiemannianMetric c w 1 2
  let g13 : Vec4 → ℝ := fun w => metricInChart4 g.toPseudoRiemannianMetric c w 1 3
  let detγ : Vec4 → ℝ := fun w => γ_chart H i w 0 0 * γ_chart H i w 1 1 - (γ_chart H i w 0 1) ^ 2
  have hdet_pos : 0 < detγ z := γ_chart_det_pos H i hz
  have hg12_cd : ContDiffAt ℝ (⊤ : ℕ∞) g12 z :=
    metricInChart4_contDiffAt g.toPseudoRiemannianMetric c hc 1 2 hz
  have hg13_cd : ContDiffAt ℝ (⊤ : ℕ∞) g13 z :=
    metricInChart4_contDiffAt g.toPseudoRiemannianMetric c hc 1 3 hz
  have hdet_cd : ContDiffAt ℝ (⊤ : ℕ∞) detγ z :=
    ((contDiffAt_γ_chart H i 0 0 hz).mul (contDiffAt_γ_chart H i 1 1 hz)).sub
      ((contDiffAt_γ_chart H i 0 1 hz).pow 2)
  fin_cases A
  · have hev : (fun w => bv_chart H i w 0) =ᶠ[𝓝 z]
        fun w => (-(γ_chart H i w 1 1 * g12 w - γ_chart H i w 0 1 * g13 w)) / detγ w := by
      filter_upwards [c.open_target.mem_nhds hz] with w hw
      have hw_det : detγ w ≠ 0 := (γ_chart_det_pos H i hw).ne'
      have hm12 : g12 w = -(γ_chart H i w 0 0 * bv_chart H i w 0 + γ_chart H i w 1 0 * bv_chart H i w 1) := by
        have h := metricInChart4_collarChart4 H i hw 1 2
        have h2 := sphericalDoubleNullMat4_one_ang (Ω_chart H i w) (γ_chart H i w) (bv_chart H i w) 0
        dsimp [angIdx4] at h2
        change metricInChart4 g.toPseudoRiemannianMetric (collarChart4 H i) w 1 2 = _
        rw [h, h2]
        simp [Fin.sum_univ_two]
      have hm13 : g13 w = -(γ_chart H i w 0 1 * bv_chart H i w 0 + γ_chart H i w 1 1 * bv_chart H i w 1) := by
        have h := metricInChart4_collarChart4 H i hw 1 3
        have h3 := sphericalDoubleNullMat4_one_ang (Ω_chart H i w) (γ_chart H i w) (bv_chart H i w) 1
        dsimp [angIdx4] at h3
        change metricInChart4 g.toPseudoRiemannianMetric (collarChart4 H i) w 1 3 = _
        rw [h, h3]
        simp [Fin.sum_univ_two]
      have hsym : γ_chart H i w 1 0 = γ_chart H i w 0 1 := γ_chart_symm H i w 1 0
      rw [hm12, hm13, hsym, eq_div_iff hw_det]
      dsimp [detγ]
      ring
    exact (((((contDiffAt_γ_chart H i 1 1 hz).mul hg12_cd).sub
      ((contDiffAt_γ_chart H i 0 1 hz).mul hg13_cd)).neg).div hdet_cd hdet_pos.ne').congr_of_eventuallyEq hev
  · have hev : (fun w => bv_chart H i w 1) =ᶠ[𝓝 z]
        fun w => (-(γ_chart H i w 0 0 * g13 w - γ_chart H i w 0 1 * g12 w)) / detγ w := by
      filter_upwards [c.open_target.mem_nhds hz] with w hw
      have hw_det : detγ w ≠ 0 := (γ_chart_det_pos H i hw).ne'
      have hm12 : g12 w = -(γ_chart H i w 0 0 * bv_chart H i w 0 + γ_chart H i w 1 0 * bv_chart H i w 1) := by
        have h := metricInChart4_collarChart4 H i hw 1 2
        have h2 := sphericalDoubleNullMat4_one_ang (Ω_chart H i w) (γ_chart H i w) (bv_chart H i w) 0
        dsimp [angIdx4] at h2
        change metricInChart4 g.toPseudoRiemannianMetric (collarChart4 H i) w 1 2 = _
        rw [h, h2]
        simp [Fin.sum_univ_two]
      have hm13 : g13 w = -(γ_chart H i w 0 1 * bv_chart H i w 0 + γ_chart H i w 1 1 * bv_chart H i w 1) := by
        have h := metricInChart4_collarChart4 H i hw 1 3
        have h3 := sphericalDoubleNullMat4_one_ang (Ω_chart H i w) (γ_chart H i w) (bv_chart H i w) 1
        dsimp [angIdx4] at h3
        change metricInChart4 g.toPseudoRiemannianMetric (collarChart4 H i) w 1 3 = _
        rw [h, h3]
        simp [Fin.sum_univ_two]
      have hsym : γ_chart H i w 1 0 = γ_chart H i w 0 1 := γ_chart_symm H i w 1 0
      rw [hm12, hm13, hsym, eq_div_iff hw_det]
      dsimp [detγ]
      ring
    exact (((((contDiffAt_γ_chart H i 0 0 hz).mul hg13_cd).sub
      ((contDiffAt_γ_chart H i 0 1 hz).mul hg12_cd)).neg).div hdet_cd hdet_pos.ne').congr_of_eventuallyEq hev

/-! ## Section 4: Smooth Null/Screen Frame `(L_field, E₄_field, E₁_field, E₂_field)` -/

/-- Incoming null generator `L = ∂_v + b_v^0 ∂_{y^0} + b_v^1 ∂_{y^1}` on `(collarChart4 H i).source`. -/
def L_field (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    PseudoRiemannianMetric.TangentField I₄ M :=
  let c := collarChart4 H i
  fun q =>
    AtlasChart.field c (basisVec4 1) q +
    bv_chart H i (c q) 0 • AtlasChart.field c (basisVec4 2) q +
    bv_chart H i (c q) 1 • AtlasChart.field c (basisVec4 3) q

/-- Affine incoming null geodesic generator `E₄ = Ω_sq⁻¹ L` on `(collarChart4 H i).source`. -/
def E₄_field (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    PseudoRiemannianMetric.TangentField I₄ M :=
  let c := collarChart4 H i
  fun q => (Ω_chart H i (c q))⁻¹ • L_field H i q

/-- Gram–Schmidt coefficient `c₁₀(z) = (γ₀₀(z))^{-1/2}`. -/
def gsCoeff10 (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) : ℝ :=
  (Real.sqrt (γ_chart H i z 0 0))⁻¹

/-- Gram–Schmidt coefficient `c₂₁(z) = (γ₁₁(z) - γ₁₀(z)² / γ₀₀(z))^{-1/2}`. -/
def gsCoeff21 (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) : ℝ :=
  (Real.sqrt ((γ_chart H i z 0 0 * γ_chart H i z 1 1 - (γ_chart H i z 0 1) ^ 2) /
    γ_chart H i z 0 0))⁻¹

/-- Gram–Schmidt coefficient `c₂₀(z) = -c₂₁(z) * (γ₁₀(z) / γ₀₀(z))`. -/
def gsCoeff20 (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) (z : Vec4) : ℝ :=
  -gsCoeff21 H i z * (γ_chart H i z 0 1 / γ_chart H i z 0 0)

/-- First Gram–Schmidt orthonormal screen vector field `E₁` on `(collarChart4 H i).source`. -/
def E₁_field (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    PseudoRiemannianMetric.TangentField I₄ M :=
  let c := collarChart4 H i
  fun q => gsCoeff10 H i (c q) • AtlasChart.field c (basisVec4 2) q

/-- Second Gram–Schmidt orthonormal screen vector field `E₂` on `(collarChart4 H i).source`. -/
def E₂_field (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    PseudoRiemannianMetric.TangentField I₄ M :=
  let c := collarChart4 H i
  fun q =>
    gsCoeff20 H i (c q) • AtlasChart.field c (basisVec4 2) q +
    gsCoeff21 H i (c q) • AtlasChart.field c (basisVec4 3) q

lemma contDiffAt_gsCoeff10 (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (gsCoeff10 H i) z := by
  have h00 := γ_chart_zero_zero_pos H i hz
  have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Real.sqrt (γ_chart H i w 0 0)) z :=
    (Real.contDiffAt_sqrt h00.ne').of_le le_top |>.comp z (contDiffAt_γ_chart H i 0 0 hz)
  exact hsqrt.inv (Real.sqrt_pos.mpr h00).ne'

lemma contDiffAt_gsCoeff21 (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (gsCoeff21 H i) z := by
  have h00 := γ_chart_zero_zero_pos H i hz
  have hdet := γ_chart_det_pos H i hz
  have hquot_pos : 0 < (γ_chart H i z 0 0 * γ_chart H i z 1 1 - (γ_chart H i z 0 1) ^ 2) /
      γ_chart H i z 0 0 := div_pos hdet h00
  have hquot_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w => (γ_chart H i w 0 0 * γ_chart H i w 1 1 - (γ_chart H i w 0 1) ^ 2) /
        γ_chart H i w 0 0) z :=
    (((contDiffAt_γ_chart H i 0 0 hz).mul (contDiffAt_γ_chart H i 1 1 hz)).sub
      ((contDiffAt_γ_chart H i 0 1 hz).pow 2)).div (contDiffAt_γ_chart H i 0 0 hz) h00.ne'
  have hsqrt := (Real.contDiffAt_sqrt hquot_pos.ne').of_le le_top |>.comp z hquot_cd
  exact hsqrt.inv (Real.sqrt_pos.mpr hquot_pos).ne'

lemma contDiffAt_gsCoeff20 (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {z : Vec4} (hz : z ∈ (collarChart4 H i).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (gsCoeff20 H i) z := by
  have h00 := γ_chart_zero_zero_pos H i hz
  exact (contDiffAt_gsCoeff21 H i hz).neg.mul
    ((contDiffAt_γ_chart H i 0 1 hz).div (contDiffAt_γ_chart H i 0 0 hz) h00.ne')

lemma smooth_L_field (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    SmoothTangentFieldOn4 (collarChart4 H i).source (L_field H i) := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  intro q hq
  have hz : c q ∈ c.target := c.map_source hq
  have hc_cm := contMDiffAt_of_mem_maximalAtlas hc hq
  have hb0 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q' => bv_chart H i (c q') 0) q :=
    (contDiffAt_bv_chart_coord H i 0 hz).contMDiffAt.comp q hc_cm
  have hb1 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q' => bv_chart H i (c q') 1) q :=
    (contDiffAt_bv_chart_coord H i 1 hz).contMDiffAt.comp q hc_cm
  have hf1 := AtlasChart.field_smooth c hc (basisVec4 1) hq
  have hf2 := AtlasChart.field_smooth c hc (basisVec4 2) hq
  have hf3 := AtlasChart.field_smooth c hc (basisVec4 3) hq
  exact ((hf1.add_section (hb0.smul_section hf2)).add_section (hb1.smul_section hf3)).contMDiffWithinAt

lemma smooth_E₄_field (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    SmoothTangentFieldOn4 (collarChart4 H i).source (E₄_field H i) := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  intro q hq
  have hz : c q ∈ c.target := c.map_source hq
  have hc_cm := contMDiffAt_of_mem_maximalAtlas hc hq
  have hΩ_inv : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q' => (Ω_chart H i (c q'))⁻¹) q :=
    ((contDiffAt_Ω_chart H i hz).inv (Ω_chart_pos H i hz).ne').contMDiffAt.comp q hc_cm
  have hL : ContMDiffAt I₄ (𝓘(ℝ, Vec4)).tangent ∞
      (fun q' => TotalSpace.mk' Vec4 (E := TangentSpace I₄) q' (L_field H i q')) q :=
    (smooth_L_field H i).contMDiffAt (c.open_source.mem_nhds hq)
  exact (hΩ_inv.smul_section hL).contMDiffWithinAt

lemma smooth_E₁_field (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    SmoothTangentFieldOn4 (collarChart4 H i).source (E₁_field H i) := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  intro q hq
  have hz : c q ∈ c.target := c.map_source hq
  have hc_cm := contMDiffAt_of_mem_maximalAtlas hc hq
  have hc10 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q' => gsCoeff10 H i (c q')) q :=
    (contDiffAt_gsCoeff10 H i hz).contMDiffAt.comp q hc_cm
  exact (hc10.smul_section (AtlasChart.field_smooth c hc (basisVec4 2) hq)).contMDiffWithinAt

lemma smooth_E₂_field (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts) :
    SmoothTangentFieldOn4 (collarChart4 H i).source (E₂_field H i) := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  intro q hq
  have hz : c q ∈ c.target := c.map_source hq
  have hc_cm := contMDiffAt_of_mem_maximalAtlas hc hq
  have hc20 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q' => gsCoeff20 H i (c q')) q :=
    (contDiffAt_gsCoeff20 H i hz).contMDiffAt.comp q hc_cm
  have hc21 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q' => gsCoeff21 H i (c q')) q :=
    (contDiffAt_gsCoeff21 H i hz).contMDiffAt.comp q hc_cm
  exact ((hc20.smul_section (AtlasChart.field_smooth c hc (basisVec4 2) hq)).add_section
    (hc21.smul_section (AtlasChart.field_smooth c hc (basisVec4 3) hq))).contMDiffWithinAt

/-- Pointwise agreement of `(E₄_field, E₁_field, E₂_field)` at `q = H.Φ u v ϑ` with `(E₄, E₁, E₂)`
in `Statement.lean` (`gramSchmidtScreenBasis2`). -/
lemma frame_eq_statement_at_Φ
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f) (hv : v ∈ Set.Ioo (-H.δ₀) 0)
    (hϑ : ϑ ∈ (H.e_chart i).source) :
    let q := H.Φ u v ϑ
    let dv_vec := curveVelocity (I := I₄) (fun s => H.Φ u s ϑ) v
    let ι_tan := mfderiv I₂ I₄ (fun z => H.Φ u v z) ϑ
    let gs := gramSchmidtScreenBasis2 (H.γ_screen u v) (H.e_chart i) ϑ
    L_field H i q = dv_vec + ι_tan (H.b_v u v ϑ) ∧
    E₄_field H i q = (H.Ω_sq u v ϑ)⁻¹ • (dv_vec + ι_tan (H.b_v u v ϑ)) ∧
    E₁_field H i q = ι_tan gs.1 ∧
    E₂_field H i q = ι_tan gs.2 := by
  intro q dv_vec ι_tan gs
  let c := collarChart4 H i
  let y := H.e_chart i ϑ
  have hy : y ∈ (H.e_chart i).target := (H.e_chart i).map_source hϑ
  have hsymm_y : (H.e_chart i).symm y = ϑ := (H.e_chart i).left_inv hϑ
  have hcq : c q = mkCollarVec4 u v y := collarChart4_apply_Φ H i hu hv
  have hang_cq : angProj4 (c q) = y := by rw [hcq, angProj4_mkCollarVec4]
  have hz_tgt : c q ∈ c.target := c.map_source (collarChart4_mem_source_of_Φ H i hu hv hϑ)
  have hf1 := collarChart4_field_one H i hu hv hϑ
  have hf2 := collarChart4_field_ang H i hu hv hϑ 0
  have hf3 := collarChart4_field_ang H i hu hv hϑ 1
  dsimp [angIdx4] at hf2 hf3
  let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm y
  let b1 := dsymm (EuclideanSpace.single 0 (1 : ℝ))
  let b2 := dsymm (EuclideanSpace.single 1 (1 : ℝ))
  have hbv_cq : bv_chart H i (c q) = mfderiv I₂ I₂ (H.e_chart i) ϑ (H.b_v u v ϑ) := by
    unfold bv_chart
    rw [hcq, angProj4_mkCollarVec4, mkCollarVec4_zero, mkCollarVec4_one, hsymm_y]
  have hbv_eq : H.b_v u v ϑ =
      (bv_chart H i (c q) 0) • b1 + (bv_chart H i (c q) 1) • b2 := by
    have hinv_comp : dsymm (bv_chart H i (c q)) = H.b_v u v ϑ := by
      rw [hbv_cq]
      exact mfderiv_e_chart_symm_apply H i hϑ (H.b_v u v ϑ)
    have hvec2 : bv_chart H i (c q) =
        (bv_chart H i (c q) 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (bv_chart H i (c q) 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext A; fin_cases A <;> simp
    calc
      H.b_v u v ϑ = dsymm (bv_chart H i (c q)) := hinv_comp.symm
      _ = (bv_chart H i (c q) 0) • b1 + (bv_chart H i (c q) 1) • b2 := by
        conv_lhs => rw [hvec2]
        simp [map_add, map_smul, b1, b2]
  have hL : L_field H i q = dv_vec + ι_tan (H.b_v u v ϑ) := by
    unfold L_field
    change AtlasChart.field c (basisVec4 1) q +
        bv_chart H i (c q) 0 • AtlasChart.field c (basisVec4 2) q +
        bv_chart H i (c q) 1 • AtlasChart.field c (basisVec4 3) q = _
    rw [hf1, hf2, hf3, hbv_eq, map_add, map_smul, map_smul, add_assoc]
  have hΩ : Ω_chart H i (c q) = H.Ω_sq u v ϑ := by
    unfold Ω_chart; rw [hcq]; simp [hsymm_y]
  have hE4 : E₄_field H i q = (H.Ω_sq u v ϑ)⁻¹ • (dv_vec + ι_tan (H.b_v u v ϑ)) := by
    unfold E₄_field
    change (Ω_chart H i (c q))⁻¹ • L_field H i q = _
    rw [hΩ, hL]
  have hγ_eq : ∀ A B : Fin 2,
      γ_chart H i (c q) A B =
        H.γ_screen u v ϑ (dsymm (EuclideanSpace.single A (1 : ℝ)))
          (dsymm (EuclideanSpace.single B (1 : ℝ))) := by
    intro A B
    unfold γ_chart
    rw [hcq, angProj4_mkCollarVec4, mkCollarVec4_zero, mkCollarVec4_one, hsymm_y]
  have hE1 : E₁_field H i q = ι_tan gs.1 := by
    unfold E₁_field gsCoeff10
    dsimp only [q, gs, gramSchmidtScreenBasis2] at *
    rw [hf2, hγ_eq 0 0, map_smul]
  have hE2 : E₂_field H i q = ι_tan gs.2 := by
    unfold E₂_field gsCoeff20 gsCoeff21
    dsimp only [q, gs, gramSchmidtScreenBasis2] at *
    rw [hf2, hf3, hγ_eq 0 0, hγ_eq 0 1, hγ_eq 1 1]
    have h00_pos : 0 < H.γ_screen u v ϑ b1 b1 := by
      rw [← hγ_eq 0 0]; exact γ_chart_zero_zero_pos H i hz_tgt
    have hsym10 : H.γ_screen u v ϑ b2 b1 = H.γ_screen u v ϑ b1 b2 := H.hγ_symm u v ϑ b2 b1
    let g00 := H.γ_screen u v ϑ b1 b1
    let g01 := H.γ_screen u v ϑ b1 b2
    let g11 := H.γ_screen u v ϑ b2 b2
    let e1 := (Real.sqrt g00)⁻¹ • b1
    let b2_orth := b2 - (H.γ_screen u v ϑ b2 e1) • e1
    have hge1 : H.γ_screen u v ϑ b2 e1 = (Real.sqrt g00)⁻¹ * g01 := by
      dsimp [e1]; rw [map_smul, smul_eq_mul, hsym10]
    have hsq_g00 : (Real.sqrt g00)⁻¹ * g01 * (Real.sqrt g00)⁻¹ = g01 / g00 := by
      rw [mul_comm ((Real.sqrt g00)⁻¹) g01, mul_assoc, ← mul_inv,
        Real.mul_self_sqrt h00_pos.le, div_eq_mul_inv]
    have hg00_def : H.γ_screen u v ϑ b1 b1 = g00 := rfl
    have hg01_def : H.γ_screen u v ϑ b1 b2 = g01 := rfl
    have hg11_def : H.γ_screen u v ϑ b2 b2 = g11 := rfl
    have hb2_orth_norm : H.γ_screen u v ϑ b2_orth b2_orth = (g00 * g11 - g01 ^ 2) / g00 := by
      dsimp [b2_orth, e1]
      rw [hge1, smul_smul, hsq_g00]
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsym10,
        hg00_def, hg01_def, hg11_def]
      rw [eq_div_iff h00_pos.ne']
      have hdiv_cancel : g01 / g00 * g00 = g01 := div_mul_cancel₀ g01 h00_pos.ne'
      nlinarith [hdiv_cancel]
    have hb2_orth_eq : b2_orth = -(g01 / g00) • b1 + b2 := by
      dsimp [b2_orth, e1]
      rw [hge1, smul_smul, hsq_g00, sub_eq_add_neg, ← neg_smul, add_comm]
    change (-(Real.sqrt ((g00 * g11 - g01 ^ 2) / g00))⁻¹ * (g01 / g00)) • ι_tan b1 +
        (Real.sqrt ((g00 * g11 - g01 ^ 2) / g00))⁻¹ • ι_tan b2 =
      ι_tan ((Real.sqrt (H.γ_screen u v ϑ b2_orth b2_orth))⁻¹ • b2_orth)
    rw [hb2_orth_norm, hb2_orth_eq, map_smul, map_add, map_smul, smul_add, smul_smul]
    congr 2
    ring
  exact ⟨hL, hE4, hE1, hE2⟩

/-! ## Section 5: Orthonormality, Null Geodesic `∇_{E₄} E₄ = 0`, and Screen Integrability -/

lemma frame_orthonormal_and_null
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {q : M} (hq : q ∈ (collarChart4 H i).source) :
    E₄_field H i q ≠ 0 ∧
    g.form q (E₄_field H i q) (E₄_field H i q) = 0 ∧
    g.form q (E₄_field H i q) (E₁_field H i q) = 0 ∧
    g.form q (E₄_field H i q) (E₂_field H i q) = 0 ∧
    g.form q (E₁_field H i q) (E₁_field H i q) = 1 ∧
    g.form q (E₂_field H i q) (E₂_field H i q) = 1 ∧
    g.form q (E₁_field H i q) (E₂_field H i q) = 0 := by
  rcases hq with ⟨hq_col, hq_ϑ⟩
  obtain ⟨hu, hv, hΦ_eq⟩ := H.hΦ_right_inv q hq_col
  set u := H.u_coord q
  set v := H.v_coord q
  set ϑ := H.ϑ_coord q
  change H.Φ u v ϑ = q at hΦ_eq
  rw [← hΦ_eq]
  obtain ⟨hL_eq, hE4_eq, hE1_eq, hE2_eq⟩ := frame_eq_statement_at_Φ H i hu hv hq_ϑ
  obtain ⟨hLL, _, hLdu, h_orth, h_scr, _, _⟩ := H.hmetric u hu v hv ϑ
  have hΩ_pos : 0 < H.Ω_sq u v ϑ := H.hΩ_pos u hu v hv ϑ
  let gs := gramSchmidtScreenBasis2 (H.γ_screen u v) (H.e_chart i) ϑ
  have hE4_ne : E₄_field H i (H.Φ u v ϑ) ≠ 0 := by
    intro h0
    have hpair : g.form (H.Φ u v ϑ) (E₄_field H i (H.Φ u v ϑ))
        (curveVelocity (I := I₄) (fun s => H.Φ s v ϑ) u) = -2 := by
      rw [hE4_eq, map_smul, smul_apply, smul_eq_mul, hLdu]
      field_simp [hΩ_pos.ne']
    rw [h0, map_zero, zero_apply] at hpair
    norm_num at hpair
  have hnull : g.form (H.Φ u v ϑ) (E₄_field H i (H.Φ u v ϑ)) (E₄_field H i (H.Φ u v ϑ)) = 0 := by
    rw [hE4_eq, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      hLL, mul_zero, mul_zero]
  have horth1 : g.form (H.Φ u v ϑ) (E₄_field H i (H.Φ u v ϑ)) (E₁_field H i (H.Φ u v ϑ)) = 0 := by
    rw [hE4_eq, hE1_eq, map_smul, smul_apply, smul_eq_mul, (h_orth gs.1).1, mul_zero]
  have horth2 : g.form (H.Φ u v ϑ) (E₄_field H i (H.Φ u v ϑ)) (E₂_field H i (H.Φ u v ϑ)) = 0 := by
    rw [hE4_eq, hE2_eq, map_smul, smul_apply, smul_eq_mul, (h_orth gs.2).1, mul_zero]
  let c := collarChart4 H i
  have hz_tgt : c (H.Φ u v ϑ) ∈ c.target :=
    c.map_source (collarChart4_mem_source_of_Φ H i hu hv hq_ϑ)
  set b1 : TangentSpace I₂ ϑ :=
    mfderiv I₂ I₂ (H.e_chart i).symm (H.e_chart i ϑ) (EuclideanSpace.single 0 (1 : ℝ)) with hb1_def
  set b2 : TangentSpace I₂ ϑ :=
    mfderiv I₂ I₂ (H.e_chart i).symm (H.e_chart i ϑ) (EuclideanSpace.single 1 (1 : ℝ)) with hb2_def
  set g00 : ℝ := H.γ_screen u v ϑ b1 b1 with hg00_def
  set g01 : ℝ := H.γ_screen u v ϑ b1 b2 with hg01_def
  set g11 : ℝ := H.γ_screen u v ϑ b2 b2 with hg11_def
  have hb1_pos : 0 < g00 := by
    have h1 : γ_chart H i (c (H.Φ u v ϑ)) 0 0 = g00 := by
      rw [hg00_def, hb1_def]
      unfold γ_chart
      rw [collarChart4_apply_Φ H i hu hv, angProj4_mkCollarVec4, mkCollarVec4_zero,
        mkCollarVec4_one, (H.e_chart i).left_inv hq_ϑ]
    rw [← h1]; exact γ_chart_zero_zero_pos H i hz_tgt
  set e1 : TangentSpace I₂ ϑ := (Real.sqrt g00)⁻¹ • b1 with he1_def
  have hgs1 : gs.1 = e1 := rfl
  have he1_norm : H.γ_screen u v ϑ e1 e1 = 1 := by
    rw [he1_def, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      ← hg00_def, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hb1_pos.le,
      inv_mul_cancel₀ hb1_pos.ne']
  have hnorm1 : g.form (H.Φ u v ϑ) (E₁_field H i (H.Φ u v ϑ)) (E₁_field H i (H.Φ u v ϑ)) = 1 := by
    rw [hE1_eq, h_scr, hgs1, he1_norm]
  set b2_orth : TangentSpace I₂ ϑ := b2 - (H.γ_screen u v ϑ b2 e1) • e1 with hb2_orth_def
  have hgs2 : gs.2 = (Real.sqrt (H.γ_screen u v ϑ b2_orth b2_orth))⁻¹ • b2_orth := rfl
  have horth_b2 : H.γ_screen u v ϑ e1 b2_orth = 0 := by
    rw [hb2_orth_def, (H.γ_screen u v ϑ e1).map_sub, (H.γ_screen u v ϑ e1).map_smul,
      smul_eq_mul, he1_norm, mul_one, H.hγ_symm u v ϑ e1 b2, sub_self]
  have hb2_orth_pos : 0 < H.γ_screen u v ϑ b2_orth b2_orth := by
    have hdet := γ_chart_det_pos H i hz_tgt
    have hγ00 : γ_chart H i (c (H.Φ u v ϑ)) 0 0 = g00 := by
      rw [hg00_def, hb1_def]; unfold γ_chart
      rw [collarChart4_apply_Φ H i hu hv, angProj4_mkCollarVec4, mkCollarVec4_zero,
        mkCollarVec4_one, (H.e_chart i).left_inv hq_ϑ]
    have hγ11 : γ_chart H i (c (H.Φ u v ϑ)) 1 1 = g11 := by
      rw [hg11_def, hb2_def]; unfold γ_chart
      rw [collarChart4_apply_Φ H i hu hv, angProj4_mkCollarVec4, mkCollarVec4_zero,
        mkCollarVec4_one, (H.e_chart i).left_inv hq_ϑ]
    have hγ01 : γ_chart H i (c (H.Φ u v ϑ)) 0 1 = g01 := by
      rw [hg01_def, hb1_def, hb2_def]; unfold γ_chart
      rw [collarChart4_apply_Φ H i hu hv, angProj4_mkCollarVec4, mkCollarVec4_zero,
        mkCollarVec4_one, (H.e_chart i).left_inv hq_ϑ]
    rw [hγ00, hγ11, hγ01] at hdet
    have hge1 : H.γ_screen u v ϑ b2 e1 = (Real.sqrt g00)⁻¹ * g01 := by
      rw [he1_def, map_smul, smul_eq_mul, H.hγ_symm u v ϑ b2 b1, ← hg01_def]
    have hnorm_orth : H.γ_screen u v ϑ b2_orth b2_orth = (g00 * g11 - g01 ^ 2) / g00 := by
      have horth_sym : H.γ_screen u v ϑ b2_orth e1 = 0 := by
        rw [H.hγ_symm]; exact horth_b2
      have hstep1 : H.γ_screen u v ϑ b2_orth b2_orth = H.γ_screen u v ϑ b2_orth b2 := by
        conv_lhs => arg 2; rw [hb2_orth_def]
        rw [(H.γ_screen u v ϑ b2_orth).map_sub, (H.γ_screen u v ϑ b2_orth).map_smul,
          smul_eq_mul, horth_sym, mul_zero, sub_zero]
      have hstep2 : H.γ_screen u v ϑ b2_orth b2 = g11 - (H.γ_screen u v ϑ b2 e1) ^ 2 := by
        conv_lhs => arg 1; rw [hb2_orth_def]
        rw [map_sub, map_smul, sub_apply, smul_apply,
          smul_eq_mul, ← hg11_def, H.hγ_symm u v ϑ e1 b2, sq]
      rw [hstep1, hstep2, hge1, mul_pow, inv_pow, Real.sq_sqrt hb1_pos.le,
        eq_div_iff hb1_pos.ne']
      have hcancel : g00⁻¹ * g01 ^ 2 * g00 = g01 ^ 2 := by
        rw [mul_comm (g00⁻¹) (g01 ^ 2), mul_assoc, inv_mul_cancel₀ hb1_pos.ne', mul_one]
      linarith [hcancel]
    rw [hnorm_orth]
    exact div_pos hdet hb1_pos
  have hnorm2 : g.form (H.Φ u v ϑ) (E₂_field H i (H.Φ u v ϑ)) (E₂_field H i (H.Φ u v ϑ)) = 1 := by
    rw [hE2_eq, h_scr, hgs2, map_smul, map_smul, smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hb2_orth_pos.le, inv_mul_cancel₀ hb2_orth_pos.ne']
  have horth12 : g.form (H.Φ u v ϑ) (E₁_field H i (H.Φ u v ϑ)) (E₂_field H i (H.Φ u v ϑ)) = 0 := by
    rw [hE1_eq, hE2_eq, h_scr, hgs1, hgs2, map_smul, smul_eq_mul, horth_b2, mul_zero]
  exact ⟨hE4_ne, hnull, horth1, horth2, hnorm1, hnorm2, horth12⟩

lemma form_L_field_basis
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {q : M} (hq : q ∈ (collarChart4 H i).source) :
    let c := collarChart4 H i
    g.form q (L_field H i q) (AtlasChart.field c (basisVec4 0) q) = -2 * Ω_chart H i (c q) ∧
    g.form q (L_field H i q) (AtlasChart.field c (basisVec4 1) q) = 0 ∧
    g.form q (L_field H i q) (AtlasChart.field c (basisVec4 2) q) = 0 ∧
    g.form q (L_field H i q) (AtlasChart.field c (basisVec4 3) q) = 0 := by
  let c := collarChart4 H i
  have hz : c q ∈ c.target := c.map_source hq
  have hsymm_q : c.symm (c q) = q := c.left_inv hq
  have hm : ∀ μ ν : Fin 4,
      g.form q (AtlasChart.field c (basisVec4 μ) q) (AtlasChart.field c (basisVec4 ν) q) =
        sphericalDoubleNullMat4 (Ω_chart H i (c q)) (γ_chart H i (c q)) (bv_chart H i (c q)) μ ν := by
    intro μ ν
    have h := metricInChart4_collarChart4 H i hz μ ν
    dsimp [metricInChart4] at h
    rwa [hsymm_q] at h
  have hsym10 := γ_chart_symm H i (c q) 1 0
  unfold L_field
  dsimp only [c] at hm hsym10 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hm,
      sphericalDoubleNullMat4_one_zero, sphericalDoubleNullMat4_two_zero,
      sphericalDoubleNullMat4_three_zero]
    ring
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hm,
      sphericalDoubleNullMat4_one_one,
      show (2 : Fin 4) = angIdx4 0 from rfl, show (3 : Fin 4) = angIdx4 1 from rfl,
      sphericalDoubleNullMat4_ang_one, Fin.sum_univ_two, hsym10]
    ring
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hm,
      show (2 : Fin 4) = angIdx4 0 from rfl, show (3 : Fin 4) = angIdx4 1 from rfl,
      sphericalDoubleNullMat4_one_ang, sphericalDoubleNullMat4_ang, Fin.sum_univ_two, hsym10]
    ring
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hm,
      show (2 : Fin 4) = angIdx4 0 from rfl, show (3 : Fin 4) = angIdx4 1 from rfl,
      sphericalDoubleNullMat4_one_ang, sphericalDoubleNullMat4_ang, Fin.sum_univ_two]
    ring

lemma mlieBracket_basis_L_field
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {q : M} (hq : q ∈ (collarChart4 H i).source) (k : Fin 4) :
    let c := collarChart4 H i
    let z := c q
    VectorField.mlieBracket I₄ (AtlasChart.field c (basisVec4 k)) (L_field H i) q =
      pderiv4 k (fun w => bv_chart H i w 0) z • AtlasChart.field c (basisVec4 2) q +
      pderiv4 k (fun w => bv_chart H i w 1) z • AtlasChart.field c (basisVec4 3) q := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  let z := c q
  have hz : z ∈ c.target := c.map_source hq
  let V_mod : Vec4 → Vec4 := Function.const Vec4 (basisVec4 k)
  let W_mod : Vec4 → Vec4 := fun w =>
    basisVec4 1 + bv_chart H i w 0 • basisVec4 2 + bv_chart H i w 1 • basisVec4 3
  have hW_cd : ContDiffAt ℝ (⊤ : ℕ∞) W_mod z :=
    (contDiffAt_const.add ((contDiffAt_bv_chart_coord H i 0 hz).smul contDiffAt_const)).add
      ((contDiffAt_bv_chart_coord H i 1 hz).smul contDiffAt_const)
  have hW_md : MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
      (fun w => TotalSpace.mk' Vec4 (E := TangentSpace I₄) w (W_mod w)) z :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr (hW_cd.of_le (by simp))).mdifferentiableAt one_ne_zero
  have hL_pull : VectorField.mpullback I₄ I₄ c W_mod = L_field H i := by
    funext r
    unfold L_field VectorField.mpullback AtlasChart.field
    dsimp [W_mod, Function.const, c]
    rw [map_add, map_add, map_smul, map_smul]
    rfl
  rw [← hL_pull]
  let : IsManifold I₄ (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₄ 2 M)
  have hnat := VectorField.mpullback_mlieBracket (I := I₄) (I' := I₄) (f := c)
    (V := V_mod) (W := W_mod)
    (constVector_mdifferentiable (basisVec4 k) z) hW_md
    (contMDiffAt_of_mem_maximalAtlas hc hq) (by simp)
  unfold AtlasChart.field
  dsimp only [V_mod, z] at hnat ⊢
  rw [← hnat]
  have hbr_mod : VectorField.mlieBracket I₄ V_mod W_mod z =
      pderiv4 k (fun w => bv_chart H i w 0) z • basisVec4 2 +
      pderiv4 k (fun w => bv_chart H i w 1) z • basisVec4 3 := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change (fderivWithin ℝ W_mod Set.univ z) (basisVec4 k) -
        (fderivWithin ℝ V_mod Set.univ z) (W_mod z) = _
    rw [fderivWithin_univ, fderivWithin_univ]
    have hV_fd : fderiv ℝ V_mod z = 0 := by
      dsimp [V_mod]; exact fderiv_const_apply (basisVec4 k)
    have hb0_d : DifferentiableAt ℝ (fun w => bv_chart H i w 0) z :=
      (contDiffAt_bv_chart_coord H i 0 hz).differentiableAt (by simp)
    have hb1_d : DifferentiableAt ℝ (fun w => bv_chart H i w 1) z :=
      (contDiffAt_bv_chart_coord H i 1 hz).differentiableAt (by simp)
    have hW_fd : HasFDerivAt W_mod
        ((fderiv ℝ (fun w => bv_chart H i w 0) z).smulRight (basisVec4 2) +
         (fderiv ℝ (fun w => bv_chart H i w 1) z).smulRight (basisVec4 3)) z := by
      have h1 := (hb0_d.hasFDerivAt.smul_const (basisVec4 2)).const_add (basisVec4 1)
      have h2 := hb1_d.hasFDerivAt.smul_const (basisVec4 3)
      exact h1.add h2
    rw [hV_fd, hW_fd.fderiv]
    simp [pderiv4]
  unfold VectorField.mpullback
  dsimp only [z] at hbr_mod ⊢
  rw [hbr_mod, map_add, map_smul, map_smul]
  rfl

lemma form_E₄_mlieBracket_screen_zero
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {q : M} (hq : q ∈ (collarChart4 H i).source) :
    g.form q (E₄_field H i q) (VectorField.mlieBracket I₄ (E₁_field H i) (E₂_field H i) q) = 0 := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  let z := c q
  have hz : z ∈ c.target := c.map_source hq
  let V_mod : Vec4 → Vec4 := fun w => gsCoeff10 H i w • basisVec4 2
  let W_mod : Vec4 → Vec4 := fun w => gsCoeff20 H i w • basisVec4 2 + gsCoeff21 H i w • basisVec4 3
  have hV_cd : ContDiffAt ℝ (⊤ : ℕ∞) V_mod z :=
    (contDiffAt_gsCoeff10 H i hz).smul contDiffAt_const
  have hW_cd : ContDiffAt ℝ (⊤ : ℕ∞) W_mod z :=
    ((contDiffAt_gsCoeff20 H i hz).smul contDiffAt_const).add
      ((contDiffAt_gsCoeff21 H i hz).smul contDiffAt_const)
  have hV_md : MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
      (fun w => TotalSpace.mk' Vec4 (E := TangentSpace I₄) w (V_mod w)) z :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr (hV_cd.of_le (by simp))).mdifferentiableAt one_ne_zero
  have hW_md : MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
      (fun w => TotalSpace.mk' Vec4 (E := TangentSpace I₄) w (W_mod w)) z :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr (hW_cd.of_le (by simp))).mdifferentiableAt one_ne_zero
  have hE1_pull : VectorField.mpullback I₄ I₄ c V_mod = E₁_field H i := by
    funext r
    unfold E₁_field VectorField.mpullback AtlasChart.field
    dsimp [V_mod, Function.const, c]
    rw [map_smul]
    rfl
  have hE2_pull : VectorField.mpullback I₄ I₄ c W_mod = E₂_field H i := by
    funext r
    unfold E₂_field VectorField.mpullback AtlasChart.field
    dsimp [W_mod, Function.const, c]
    rw [map_add, map_smul, map_smul]
    rfl
  rw [← hE1_pull, ← hE2_pull]
  let : IsManifold I₄ (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₄ 2 M)
  have hnat := VectorField.mpullback_mlieBracket (I := I₄) (I' := I₄) (f := c)
    (V := V_mod) (W := W_mod) hV_md hW_md
    (contMDiffAt_of_mem_maximalAtlas hc hq) (by simp)
  rw [← hnat]
  let B_vec : Vec4 := VectorField.mlieBracket I₄ V_mod W_mod z
  have hB01 : B_vec 0 = 0 ∧ B_vec 1 = 0 := by
    dsimp [B_vec]
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change ((fderivWithin ℝ W_mod Set.univ z) (V_mod z) -
        (fderivWithin ℝ V_mod Set.univ z) (W_mod z)) 0 = 0 ∧
      ((fderivWithin ℝ W_mod Set.univ z) (V_mod z) -
        (fderivWithin ℝ V_mod Set.univ z) (W_mod z)) 1 = 0
    rw [fderivWithin_univ, fderivWithin_univ]
    have hV_d := hV_cd.differentiableAt (by simp)
    have hW_d := hW_cd.differentiableAt (by simp)
    have hproj_zero : ∀ (F : Vec4 → Vec4) (μ : Fin 4),
        DifferentiableAt ℝ F z → (∀ w, F w μ = 0) → ∀ u : Vec4, (fderiv ℝ F z u) μ = 0 := by
      intro F μ hFd hF0 u
      have hcomp : HasFDerivAt (fun w => F w μ) ((EuclideanSpace.proj μ : _ →L[ℝ] ℝ).comp (fderiv ℝ F z)) z :=
        (EuclideanSpace.proj μ : _ →L[ℝ] ℝ).hasFDerivAt.comp z hFd.hasFDerivAt
      have hconst : (fun w => F w μ) = fun _ => (0 : ℝ) := funext hF0
      rw [hconst] at hcomp
      have heq := hcomp.fderiv
      rw [fderiv_const_apply (0 : ℝ)] at heq
      have happ := congrArg (fun L : Vec4 →L[ℝ] ℝ => L u) heq.symm
      simpa using happ
    have hV0 : ∀ w, V_mod w 0 = 0 := fun w => by simp [V_mod, basisVec4_apply]
    have hV1 : ∀ w, V_mod w 1 = 0 := fun w => by simp [V_mod, basisVec4_apply]
    have hW0 : ∀ w, W_mod w 0 = 0 := fun w => by simp [W_mod, basisVec4_apply]
    have hW1 : ∀ w, W_mod w 1 = 0 := fun w => by simp [W_mod, basisVec4_apply]
    refine ⟨?_, ?_⟩
    · simp [hproj_zero W_mod 0 hW_d hW0, hproj_zero V_mod 0 hV_d hV0]
    · simp [hproj_zero W_mod 1 hW_d hW1, hproj_zero V_mod 1 hV_d hV1]
  have hB_decomp : B_vec = B_vec 2 • basisVec4 2 + B_vec 3 • basisVec4 3 := by
    ext μ; fin_cases μ <;> simp [hB01.1, hB01.2, basisVec4_apply]
  have hpull_B : VectorField.mpullback I₄ I₄ c (VectorField.mlieBracket I₄ V_mod W_mod) q =
      B_vec 2 • AtlasChart.field c (basisVec4 2) q +
      B_vec 3 • AtlasChart.field c (basisVec4 3) q := by
    let Linv := (mfderiv I₄ I₄ c q).inverse
    have h1 : VectorField.mpullback I₄ I₄ c (VectorField.mlieBracket I₄ V_mod W_mod) q = Linv B_vec := rfl
    rw [h1]
    have h2 : Linv B_vec = Linv (B_vec 2 • basisVec4 2 + B_vec 3 • basisVec4 3) :=
      congrArg Linv hB_decomp
    rw [h2, map_add, map_smul, map_smul]
    rfl
  rw [hpull_B]
  obtain ⟨_, _, hL2, hL3⟩ := form_L_field_basis H i hq
  dsimp only [c] at hL2 hL3 ⊢
  unfold E₄_field
  simp [map_add, map_smul, smul_apply, smul_eq_mul, hL2, hL3]

/-- Affine null geodesic identity `∇_{E₄_field} E₄_field = 0` everywhere on `(collarChart4 H i).source`. -/
theorem along_E₄_field_self_zero
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {q : M} (hq : q ∈ (collarChart4 H i).source) :
    along H.C_LC (E₄_field H i) (E₄_field H i) q = 0 := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  let z := c q
  have hz : z ∈ c.target := c.map_source hq
  have hΩ_ne : Ω_chart H i z ≠ 0 := (Ω_chart_pos H i hz).ne'
  have hL_md : MDiffTangentFieldAt4 (L_field H i) q :=
    ((smooth_L_field H i).contMDiffAt (c.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  let fΩ : M → ℝ := fun q' => Ω_chart H i (c q')
  let L_Ω : ℝ := mvfderiv I₄ fΩ q (L_field H i q)
  obtain ⟨hL0, hL1, hL2, hL3⟩ := form_L_field_basis H i hq
  have hDLL : H.C_LC (L_field H i) q (L_field H i q) = (L_Ω / Ω_chart H i z) • L_field H i q := by
    have hbasis_eq : ∀ k : Fin 4,
        g.form q (H.C_LC (L_field H i) q (L_field H i q) - (L_Ω / Ω_chart H i z) • L_field H i q)
          (AtlasChart.field c (basisVec4 k) q) = 0 := by
      intro k
      let dk := AtlasChart.field c (basisVec4 k)
      have hdk_md := AtlasChart.field_mdifferentiable c hc (basisVec4 k) hq
      have hkosz := g.toPseudoRiemannianMetric.koszul H.C_LC H.hcompat_LC H.htorsion_LC q
        (L_field H i) (L_field H i) dk hL_md hL_md hdk_md
      have hbr_LL : VectorField.mlieBracket I₄ (L_field H i) (L_field H i) q = 0 := by
        simp
      have hbr_Lk_orth : g.form q (VectorField.mlieBracket I₄ (L_field H i) dk q) (L_field H i q) = 0 := by
        have hbr_kL_orth : g.form q (VectorField.mlieBracket I₄ dk (L_field H i) q) (L_field H i q) = 0 := by
          rw [g.symmetric, mlieBracket_basis_L_field H i hq k]
          simp [map_add, map_smul, smul_eq_mul, hL2, hL3]
        have hskew : VectorField.mlieBracket I₄ (L_field H i) dk q =
            -VectorField.mlieBracket I₄ dk (L_field H i) q := by
          have hs := congrFun (VectorField.mlieBracketWithin_swap (I := I₄)
            (V := L_field H i) (W := dk) (s := Set.univ)) q
          simpa [← VectorField.mlieBracketWithin_univ] using hs
        rw [hskew, map_neg, neg_apply, hbr_kL_orth, neg_zero]
      have hLL_zero : g.toPseudoRiemannianMetric.metricRate dk (L_field H i) (L_field H i) q = 0 := by
        have hev : g.toPseudoRiemannianMetric.pairField (L_field H i) (L_field H i) =ᶠ[𝓝 q]
            fun _ => (0 : ℝ) := by
          filter_upwards [c.open_source.mem_nhds hq] with r hr
          obtain ⟨_, h1, h2, h3⟩ := form_L_field_basis H i hr
          have h1' : g.form r (L_field H i r) (AtlasChart.field c (basisVec4 1) r) = 0 := h1
          have h2' : g.form r (L_field H i r) (AtlasChart.field c (basisVec4 2) r) = 0 := h2
          have h3' : g.form r (L_field H i r) (AtlasChart.field c (basisVec4 3) r) = 0 := h3
          change g.form r (L_field H i r) (L_field H i r) = 0
          have hexp : L_field H i r =
              AtlasChart.field c (basisVec4 1) r +
              bv_chart H i (c r) 0 • AtlasChart.field c (basisVec4 2) r +
              bv_chart H i (c r) 1 • AtlasChart.field c (basisVec4 3) r := rfl
          calc
            g.form r (L_field H i r) (L_field H i r)
              = g.form r (L_field H i r)
                  (AtlasChart.field c (basisVec4 1) r +
                   bv_chart H i (c r) 0 • AtlasChart.field c (basisVec4 2) r +
                   bv_chart H i (c r) 1 • AtlasChart.field c (basisVec4 3) r) :=
                congrArg (g.form r (L_field H i r)) hexp
            _ = 0 := by
                simp only [map_add, map_smul, smul_eq_mul, h1', h2', h3']
                ring
        unfold PseudoRiemannianMetric.metricRate
        rw [hev.mfderiv_eq]
        simp
      have hsym_rate : g.toPseudoRiemannianMetric.metricRate (L_field H i) dk (L_field H i) q =
          g.toPseudoRiemannianMetric.metricRate (L_field H i) (L_field H i) dk q := by
        have hfun : g.toPseudoRiemannianMetric.pairField dk (L_field H i) =
            g.toPseudoRiemannianMetric.pairField (L_field H i) dk :=
          funext fun r => g.symmetric _ _ _
        unfold PseudoRiemannianMetric.metricRate
        rw [hfun]
      simp only [hbr_LL, map_zero, zero_apply, hbr_Lk_orth, hLL_zero, hsym_rate] at hkosz
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
      fin_cases k
      · have hrate0 : g.toPseudoRiemannianMetric.metricRate (L_field H i) (L_field H i)
            (AtlasChart.field c (basisVec4 0)) q = -2 * L_Ω := by
          have hev : g.toPseudoRiemannianMetric.pairField (L_field H i)
              (AtlasChart.field c (basisVec4 0)) =ᶠ[𝓝 q] fun r => -2 * fΩ r := by
            filter_upwards [c.open_source.mem_nhds hq] with r hr
            exact (form_L_field_basis H i hr).1
          have hm : g.toPseudoRiemannianMetric.metricRate (L_field H i) (L_field H i)
              (AtlasChart.field c (basisVec4 0)) q =
              mvfderiv I₄ (g.toPseudoRiemannianMetric.pairField (L_field H i)
                (AtlasChart.field c (basisVec4 0))) q (L_field H i q) := rfl
          rw [hm]
          have hev_mv : mvfderiv I₄ (g.toPseudoRiemannianMetric.pairField (L_field H i)
              (AtlasChart.field c (basisVec4 0))) q (L_field H i q) =
              mvfderiv I₄ ((fun x : ℝ => (-2 : ℝ) * x) ∘ fΩ) q (L_field H i q) := by
            unfold mvfderiv
            rw [hev.mfderiv_eq]
            rfl
          rw [hev_mv]
          have hfΩ_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) fΩ q :=
            (((contDiffAt_Ω_chart H i hz).contMDiffAt.comp q
              (contMDiffAt_of_mem_maximalAtlas hc hq)).mdifferentiableAt (by simp))
          have hmul_fd : HasFDerivAt (fun x : ℝ => (-2 : ℝ) * x)
              (ContinuousLinearMap.toSpanSingleton ℝ (-2 : ℝ)) (fΩ q) :=
            ((hasDerivAt_id (fΩ q)).const_mul (-2 : ℝ) |>.congr_deriv (mul_one (-2 : ℝ))).hasFDerivAt
          have hmul_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => (-2 : ℝ) * x) (fΩ q) :=
            hmul_fd.differentiableAt.mdifferentiableAt
          rw [mvfderiv_comp q hmul_md hfΩ_md, ContinuousLinearMap.comp_apply,
            mvfderiv_eq_fderiv, hmul_fd.fderiv, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          have hfts : (NormedSpace.fromTangentSpace (fΩ q)).toContinuousLinearMap
              (mfderiv I₄ 𝓘(ℝ, ℝ) fΩ q (L_field H i q)) = L_Ω := rfl
          rw [hfts]
          ring
        dsimp [dk] at hkosz ⊢
        rw [hrate0] at hkosz
        rw [hL0]
        have h1 : g.form q (H.C_LC (L_field H i) q (L_field H i q))
            (AtlasChart.field c (basisVec4 0) q) = -2 * L_Ω := by linarith
        rw [h1]
        field_simp [hΩ_ne]
        ring
      · have hrate1 : g.toPseudoRiemannianMetric.metricRate (L_field H i) (L_field H i)
            (AtlasChart.field c (basisVec4 1)) q = 0 := by
          have hev : g.toPseudoRiemannianMetric.pairField (L_field H i)
              (AtlasChart.field c (basisVec4 1)) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
            filter_upwards [c.open_source.mem_nhds hq] with r hr
            exact (form_L_field_basis H i hr).2.1
          unfold PseudoRiemannianMetric.metricRate; rw [hev.mfderiv_eq]; simp
        dsimp [dk] at hkosz ⊢
        rw [hrate1] at hkosz
        rw [hL1]
        linarith
      · have hrate2 : g.toPseudoRiemannianMetric.metricRate (L_field H i) (L_field H i)
            (AtlasChart.field c (basisVec4 2)) q = 0 := by
          have hev : g.toPseudoRiemannianMetric.pairField (L_field H i)
              (AtlasChart.field c (basisVec4 2)) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
            filter_upwards [c.open_source.mem_nhds hq] with r hr
            exact (form_L_field_basis H i hr).2.2.1
          unfold PseudoRiemannianMetric.metricRate; rw [hev.mfderiv_eq]; simp
        dsimp [dk] at hkosz ⊢
        rw [hrate2] at hkosz
        rw [hL2]
        linarith
      · have hrate3 : g.toPseudoRiemannianMetric.metricRate (L_field H i) (L_field H i)
            (AtlasChart.field c (basisVec4 3)) q = 0 := by
          have hev : g.toPseudoRiemannianMetric.pairField (L_field H i)
              (AtlasChart.field c (basisVec4 3)) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
            filter_upwards [c.open_source.mem_nhds hq] with r hr
            exact (form_L_field_basis H i hr).2.2.2
          unfold PseudoRiemannianMetric.metricRate; rw [hev.mfderiv_eq]; simp
        dsimp [dk] at hkosz ⊢
        rw [hrate3] at hkosz
        rw [hL3]
        linarith
    obtain ⟨B, hB_eq, _⟩ := exists_chartBasis4 c hc hq
    have hform_zero : g.form q
        (H.C_LC (L_field H i) q (L_field H i q) - (L_Ω / Ω_chart H i z) • L_field H i q) = 0 := by
      ext w
      conv_lhs => rw [← B.sum_repr w]
      simp only [Fin.sum_univ_four, map_add, map_smul, smul_eq_mul, hB_eq, hbasis_eq,
        mul_zero, add_zero, zero_apply]
    exact sub_eq_zero.mp (g.nondegenerate q (hform_zero.trans (map_zero (g.form q)).symm))
  let finv : M → ℝ := fun q' => (fΩ q')⁻¹
  have hfΩ_ne : fΩ q ≠ 0 := hΩ_ne
  have hfΩ_cm : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ fΩ q :=
    (contDiffAt_Ω_chart H i hz).contMDiffAt.comp q (contMDiffAt_of_mem_maximalAtlas hc hq)
  have hfinv_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) finv q :=
    (((contDiffAt_inv ℝ hfΩ_ne).contMDiffAt).comp q hfΩ_cm).mdifferentiableAt (by simp)
  have hleib := H.C_LC.isCovariantDerivativeOnUniv.leibniz hL_md hfinv_md
  have hfinv_rate : mvfderiv I₄ finv q (L_field H i q) = -(Ω_chart H i z)⁻¹ ^ 2 * L_Ω := by
    have hinv_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t⁻¹) (fΩ q) :=
      (hasDerivAt_inv hfΩ_ne).differentiableAt.mdifferentiableAt
    change mvfderiv I₄ ((fun t : ℝ => t⁻¹) ∘ fΩ) q (L_field H i q) = _
    rw [mvfderiv_comp q hinv_md (hfΩ_cm.mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
      (hasDerivAt_inv hfΩ_ne).hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hfts : (NormedSpace.fromTangentSpace (fΩ q)).toContinuousLinearMap
        (mfderiv I₄ 𝓘(ℝ, ℝ) fΩ q (L_field H i q)) = L_Ω := rfl
    rw [hfts]
    dsimp [fΩ, z]
    field_simp [hΩ_ne]
  change (H.C_LC (finv • L_field H i) q) (finv q • L_field H i q) = 0
  rw [hleib, map_smul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hfinv_rate, hDLL,
    smul_smul, smul_add]
  have hcoef : finv q * (finv q * (L_Ω / Ω_chart H i z)) +
      finv q * (-(Ω_chart H i z)⁻¹ ^ 2 * L_Ω) = 0 := by
    dsimp [finv, fΩ, z]
    field_simp [hΩ_ne]
    ring
  rw [← add_smul, hcoef, zero_smul]

end CollarChart

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
