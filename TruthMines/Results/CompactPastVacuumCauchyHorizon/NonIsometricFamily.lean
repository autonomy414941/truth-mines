module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.ODEInterface
public import TruthMines.Results.CompactPastVacuumCauchyHorizon.AutomaticCompleteness
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pairwise Global Riemannian Non-Isometry from Exterior Scalar-Curvature Decay Exponents

Proves `not_areRiemannianIsometric3_of_scalarCurvature_power : ScalarCurvaturePowerNonIsometry3`:
on any smooth connected Hausdorff second-countable one-ended (`E.numEnds = 1`) asymptotically flat
3-manifold `(S, E)`, two smooth 3D Einstein vacuum initial data sets `D₁, D₂` whose exterior
intrinsic scalar curvatures decay with distinct positive power-law exponents `p₁ ≠ p₂` on
`E.endChart 0` have globally non-isometric Riemannian 3-metrics (`¬ AreRiemannianIsometric3`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle Finset ContinuousLinearMap
open scoped Manifold ContDiff Real BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

local notation "I₃" => 𝓘(ℝ, Vec3)

/-! ### 1. Symmetry of `AreRiemannianIsometric3` and Diffeomorphism-Composed Charts -/

/-- Global smooth Riemannian isometry equivalence `AreRiemannianIsometric3` is symmetric. -/
lemma AreRiemannianIsometric3.symm
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {g₁ g₂ : PseudoRiemannianMetric I₃ S}
    (h : AreRiemannianIsometric3 g₁ g₂) :
    AreRiemannianIsometric3 g₂ g₁ := by
  rcases h with ⟨ψ, hψ, hψ_symm, hiso⟩
  refine ⟨ψ.symm, hψ_symm, hψ, fun s u v => ?_⟩
  let s' : S := ψ.symm s
  have hs' : ψ s' = s := ψ.apply_symm_apply s
  let u' : TangentSpace I₃ s' := mfderiv I₃ I₃ ψ.symm s u
  let v' : TangentSpace I₃ s' := mfderiv I₃ I₃ ψ.symm s v
  have hd_ψ : MDifferentiableAt I₃ I₃ ψ s' := (hψ s').mdifferentiableAt (by simp)
  have hd_inv : MDifferentiableAt I₃ I₃ ψ.symm s := (hψ_symm s).mdifferentiableAt (by simp)
  have hcomp_id : (ψ : S → S) ∘ (ψ.symm : S → S) = id := funext ψ.apply_symm_apply
  have hu_back : (mfderiv I₃ I₃ ψ s' u' : Vec3) = (u : Vec3) := by
    have h1 : mfderiv I₃ I₃ ((ψ : S → S) ∘ (ψ.symm : S → S)) s u = mfderiv I₃ I₃ ψ s' u' :=
      mfderiv_comp_apply s hd_ψ hd_inv u
    rw [hcomp_id, mfderiv_id] at h1
    exact (congrArg (fun w : TangentSpace I₃ (ψ s') => (w : Vec3)) h1).symm
  have hv_back : (mfderiv I₃ I₃ ψ s' v' : Vec3) = (v : Vec3) := by
    have h1 : mfderiv I₃ I₃ ((ψ : S → S) ∘ (ψ.symm : S → S)) s v = mfderiv I₃ I₃ ψ s' v' :=
      mfderiv_comp_apply s hd_ψ hd_inv v
    rw [hcomp_id, mfderiv_id] at h1
    exact (congrArg (fun w : TangentSpace I₃ (ψ s') => (w : Vec3)) h1).symm
  have hstep := (hiso s' u' v').symm
  have hcong : ∀ (p₁ p₂ : S) (a₁ b₁ : TangentSpace I₃ p₁) (a₂ b₂ : TangentSpace I₃ p₂),
      p₁ = p₂ → (a₁ : Vec3) = (a₂ : Vec3) → (b₁ : Vec3) = (b₂ : Vec3) →
      g₂.form p₁ a₁ b₁ = g₂.form p₂ a₂ b₂ := by
    rintro p _ a₁ b₁ a₂ b₂ rfl ha hb
    have ha' : a₁ = a₂ := ha
    have hb' : b₁ = b₂ := hb
    rw [ha', hb']
  exact hstep.trans (hcong (ψ s') s _ _ u v hs' hu_back hv_back)

/-- Precomposing an atlas chart `c` with a global smooth diffeomorphism `ψ : S ≃ S` yields a smooth
atlas chart `c ∘ ψ ∈ IsManifold.maximalAtlas I₃ ∞ S`. -/
def diffeoTransChart3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (ψ : S ≃ S) (hψ : ContMDiff I₃ I₃ ∞ ψ) (hψ_symm : ContMDiff I₃ I₃ ∞ ψ.symm)
    (c : OpenPartialHomeomorph S Vec3) : OpenPartialHomeomorph S Vec3 :=
  ({ toEquiv := ψ
     continuous_toFun := hψ.continuous
     continuous_invFun := hψ_symm.continuous } : Homeomorph S S).toOpenPartialHomeomorph.trans c

lemma diffeoTransChart3_mem_maximalAtlas
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (ψ : S ≃ S) (hψ : ContMDiff I₃ I₃ ∞ ψ) (hψ_symm : ContMDiff I₃ I₃ ∞ ψ.symm)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S) :
    diffeoTransChart3 ψ hψ hψ_symm c ∈ IsManifold.maximalAtlas I₃ ∞ S := by
  let c' := diffeoTransChart3 ψ hψ hψ_symm c
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro s hs
    have hψs : ψ s ∈ c.source := hs.2
    exact ((contMDiffAt_of_mem_maximalAtlas hc hψs).comp s (hψ s)).contMDiffWithinAt
  · intro y hy
    have hyt : y ∈ c.target := hy.1
    exact ((hψ_symm (c.symm y)).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas hc hyt)).contMDiffWithinAt

lemma metricInChart_diffeoTransChart3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    {g₁ g₂ : PseudoRiemannianMetric I₃ S}
    (ψ : S ≃ S) (hψ : ContMDiff I₃ I₃ ∞ ψ) (hψ_symm : ContMDiff I₃ I₃ ∞ ψ.symm)
    (hiso : ∀ (s : S) (u v : TangentSpace I₃ s),
      g₂.form (ψ s) (mfderiv I₃ I₃ ψ s u) (mfderiv I₃ I₃ ψ s v) = g₁.form s u v)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {y : Vec3} (hy : y ∈ c.target) :
    AtlasChart.metricInChart g₁ (diffeoTransChart3 ψ hψ hψ_symm c) y =
      AtlasChart.metricInChart g₂ c y := by
  let c' := diffeoTransChart3 ψ hψ hψ_symm c
  have hc' : c' ∈ IsManifold.maximalAtlas I₃ ∞ S :=
    diffeoTransChart3_mem_maximalAtlas ψ hψ hψ_symm c hc
  have hy' : y ∈ c'.target := ⟨hy, trivial⟩
  ext u v
  rw [metricInChart_eq_chartBilin3 g₁ c' hc' hy' u v,
    metricInChart_eq_chartBilin3 g₂ c hc hy u v]
  unfold chartBilin3
  have hsymm_fn : (c'.symm : Vec3 → S) = (ψ.symm : S → S) ∘ (c.symm : Vec3 → S) := rfl
  let q : S := c.symm y
  let s : S := ψ.symm q
  have hψs : ψ s = q := ψ.apply_symm_apply q
  have hd_csymm : MDifferentiableAt I₃ I₃ c.symm y :=
    (contMDiffAt_symm_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)
  have hd_ψsymm : MDifferentiableAt I₃ I₃ ψ.symm q := (hψ_symm q).mdifferentiableAt (by simp)
  have hd_ψ : MDifferentiableAt I₃ I₃ ψ s := (hψ s).mdifferentiableAt (by simp)
  have hcomp_id : (ψ : S → S) ∘ (ψ.symm : S → S) = id := funext ψ.apply_symm_apply
  have hvec : ∀ w : Vec3,
      (mfderiv I₃ I₃ ψ s (mfderiv I₃ I₃ c'.symm y w) : Vec3) =
        (mfderiv I₃ I₃ c.symm y w : Vec3) := fun w => by
    have h1 : mfderiv I₃ I₃ c'.symm y w =
        mfderiv I₃ I₃ ψ.symm q (mfderiv I₃ I₃ c.symm y w) := by
      rw [hsymm_fn]
      exact mfderiv_comp_apply y hd_ψsymm hd_csymm w
    rw [h1]
    have h2 : mfderiv I₃ I₃ ((ψ : S → S) ∘ (ψ.symm : S → S)) q (mfderiv I₃ I₃ c.symm y w) =
        mfderiv I₃ I₃ ψ s (mfderiv I₃ I₃ ψ.symm q (mfderiv I₃ I₃ c.symm y w)) :=
      mfderiv_comp_apply q hd_ψ hd_ψsymm (mfderiv I₃ I₃ c.symm y w)
    rw [hcomp_id, mfderiv_id] at h2
    exact (congrArg (fun z : TangentSpace I₃ (ψ s) => (z : Vec3)) h2).symm
  have hstep := (hiso s (mfderiv I₃ I₃ c'.symm y u) (mfderiv I₃ I₃ c'.symm y v)).symm
  have hcong : ∀ (p₁ p₂ : S) (a₁ b₁ : TangentSpace I₃ p₁) (a₂ b₂ : TangentSpace I₃ p₂),
      p₁ = p₂ → (a₁ : Vec3) = (a₂ : Vec3) → (b₁ : Vec3) = (b₂ : Vec3) →
      g₂.form p₁ a₁ b₁ = g₂.form p₂ a₂ b₂ := by
    rintro p _ a₁ b₁ a₂ b₂ rfl ha hb
    have ha' : a₁ = a₂ := ha
    have hb' : b₁ = b₂ := hb
    rw [ha', hb']
  exact hstep.trans (hcong (ψ s) q _ _ _ _ hψs (hvec u) (hvec v))

/-! ### 2. Intrinsic Ricci-Scalar Preservation Under Smooth Riemannian Isometries -/

/-- Lowered Koszul combination `½ (∂_v B_{u,·} + ∂_u B_{·,v} - ∂_· B_{v,u})` on `Vec3`. -/
private def koszulLowered3 (B : Vec3 → Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ) (u v y : Vec3) : Vec3 →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (((fderiv ℝ B y) v) u + ((fderiv ℝ B y) u).flip v -
    (ContinuousLinearMap.apply ℝ ℝ u).comp
      ((ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ) v).comp (fderiv ℝ B y)))

private lemma connectionSymbol_eq_koszul3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (g : PseudoRiemannianMetric I₃ S)
    (C : CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _))
    (hmet : g.Compatible C) (ht : C.torsion = 0)
    (c : OpenPartialHomeomorph S Vec3) (hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {y : Vec3} (hy : y ∈ c.target) (u v : Vec3) :
    AtlasChart.connectionSymbol (Module.finBasis ℝ Vec3) c C (c.symm y) u v =
      (AtlasChart.metricInChart g c y).inverse
        (koszulLowered3 (AtlasChart.metricInChart g c) u v y) := by
  let p := c.symm y
  let Γ := AtlasChart.connectionSymbol (Module.finBasis ℝ Vec3) c C p
  let B := AtlasChart.metricInChart g c y
  have hp : p ∈ c.source := c.map_target hy
  have hB := AtlasChart.metricInChart_invertible g c hc hy
  apply hB.injective
  rw [hB.self_apply_inverse]
  have he : AtlasChart.field c (Γ u v) p = C (AtlasChart.field c u) p (AtlasChart.field c v p) := by
    apply (AtlasChart.deriv_invertible c hc hp).injective
    rw [AtlasChart.push_field c hc _ hp]
    exact AtlasChart.connectionSymbol_apply (Module.finBasis ℝ Vec3) c hc C hp u v
  apply ContinuousLinearMap.ext
  intro w
  change B (Γ u v) w = koszulLowered3 (AtlasChart.metricInChart g c) u v y w
  rw [show B (Γ u v) w = g.form p (AtlasChart.field c (Γ u v) p) (AtlasChart.field c w p) from rfl,
    he]
  have hk := AtlasChart.koszul c hc g C hmet ht hp v u w
  rw [AtlasChart.metricRate_chart g c hc hy v u w,
    AtlasChart.metricRate_chart g c hc hy u w v,
    AtlasChart.metricRate_chart g c hc hy w v u] at hk
  simp only [koszulLowered3, smul_apply, add_apply, sub_apply, comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  linarith

private lemma connectionCoefficient_eq_symbol_repr3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (c : OpenPartialHomeomorph S Vec3)
    (C : CovariantDerivative I₃ Vec3 (TangentSpace I₃ : S → Type _))
    (p : S) (σ i j : Fin (Module.finrank ℝ Vec3)) :
    AtlasChart.connectionCoefficient (Module.finBasis ℝ Vec3) c C p σ i j =
      (Module.finBasis ℝ Vec3).repr
        (AtlasChart.connectionSymbol (Module.finBasis ℝ Vec3) c C p
          ((Module.finBasis ℝ Vec3) j) ((Module.finBasis ℝ Vec3) i)) σ := by
  unfold AtlasChart.connectionCoefficient
  rw [AtlasChart.connectionSymbol_basis]
  rfl

/-- Under a smooth Riemannian isometry `ψ : (S, D₁.metric) ≃ (S, D₂.metric)` between 3D vacuum
initial data sets, the algebraic Hamiltonian scalar-curvature expressions
`|K|_g² - (tr_g K)²` at `s₀` and `ψ s₀` coincide for any orthonormal bases `b₁` and `b₂`. -/
lemma vacuumScalarCurvature_eq_of_isometry3
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (D₁ D₂ : VacuumInitialData Vec3 S)
    (ψ : S ≃ S) (hψ : ContMDiff I₃ I₃ ∞ ψ) (hψ_symm : ContMDiff I₃ I₃ ∞ ψ.symm)
    (hiso : ∀ (s : S) (u v : TangentSpace I₃ s),
      D₂.metric.form (ψ s) (mfderiv I₃ I₃ ψ s u) (mfderiv I₃ I₃ ψ s v) = D₁.metric.form s u v)
    (s₀ : S)
    (b₁ : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I₃ s₀))) ℝ (TangentSpace I₃ s₀))
    (hob₁ : ∀ i j, D₁.metric.form s₀ (b₁ i) (b₁ j) = if i = j then 1 else 0)
    (b₂ : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I₃ (ψ s₀)))) ℝ
      (TangentSpace I₃ (ψ s₀)))
    (hob₂ : ∀ i j, D₂.metric.form (ψ s₀) (b₂ i) (b₂ j) = if i = j then 1 else 0) :
    (∑ i, ∑ j, (D₁.second s₀ (b₁ i) (b₁ j)) ^ 2) -
      (D₁.metric.meanCurvature D₁.second s₀) ^ 2 =
    (∑ i, ∑ j, (D₂.second (ψ s₀) (b₂ i) (b₂ j)) ^ 2) -
      (D₂.metric.meanCurvature D₂.second (ψ s₀)) ^ 2 := by
  obtain ⟨C₁, ht₁, hs₁, hcomp₁, hcon₁⟩ := D₁.constraints
  obtain ⟨C₂, ht₂, hs₂, hcomp₂, hcon₂⟩ := D₂.constraints
  have hham₁ := (hcon₁ s₀ b₁ hob₁).1
  have hham₂ := (hcon₂ (ψ s₀) b₂ hob₂).1
  have hR₁ : (∑ i, ∑ j, (D₁.second s₀ (b₁ i) (b₁ j)) ^ 2) -
      (D₁.metric.meanCurvature D₁.second s₀) ^ 2 =
      ∑ i, CurvatureOperator.ricciTensor C₁ hs₁ ht₁ s₀ (b₁ i) (b₁ i) := by linarith
  have hR₂ : (∑ i, ∑ j, (D₂.second (ψ s₀) (b₂ i) (b₂ j)) ^ 2) -
      (D₂.metric.meanCurvature D₂.second (ψ s₀)) ^ 2 =
      ∑ i, CurvatureOperator.ricciTensor C₂ hs₂ ht₂ (ψ s₀) (b₂ i) (b₂ i) := by linarith
  rw [hR₁, hR₂]
  let b₀ := Module.finBasis ℝ Vec3
  let c := chartAt Vec3 (ψ s₀)
  have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas (ψ s₀)
  have hψs₀_c : ψ s₀ ∈ c.source := mem_chart_source Vec3 (ψ s₀)
  let c' := diffeoTransChart3 ψ hψ hψ_symm c
  have hc' : c' ∈ IsManifold.maximalAtlas I₃ ∞ S :=
    diffeoTransChart3_mem_maximalAtlas ψ hψ hψ_symm c hc
  have hs₀_c' : s₀ ∈ c'.source := ⟨trivial, hψs₀_c⟩
  have hy₀_eq : c' s₀ = c (ψ s₀) := rfl
  let y₀ : Vec3 := c (ψ s₀)
  have hy₀_t : y₀ ∈ c.target := c.map_source hψs₀_c
  have hB_eq_on : ∀ y ∈ c.target,
      AtlasChart.metricInChart D₁.metric c' y = AtlasChart.metricInChart D₂.metric c y :=
    fun y hy => metricInChart_diffeoTransChart3 ψ hψ hψ_symm hiso c hc hy
  have hcoeff_eq_on : ∀ y ∈ c.target, ∀ σ i j,
      AtlasChart.connectionCoefficient b₀ c' C₁ (c'.symm y) σ i j =
        AtlasChart.connectionCoefficient b₀ c C₂ (c.symm y) σ i j := by
    intro y hy σ i j
    have hy' : y ∈ c'.target := ⟨hy, trivial⟩
    have hBev : AtlasChart.metricInChart D₁.metric c' =ᶠ[𝓝 y]
        AtlasChart.metricInChart D₂.metric c :=
      Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hy) hB_eq_on
    have hfd : fderiv ℝ (AtlasChart.metricInChart D₁.metric c') y =
        fderiv ℝ (AtlasChart.metricInChart D₂.metric c) y := hBev.fderiv_eq
    have hkos : koszulLowered3 (AtlasChart.metricInChart D₁.metric c') (b₀ j) (b₀ i) y =
        koszulLowered3 (AtlasChart.metricInChart D₂.metric c) (b₀ j) (b₀ i) y := by
      simp only [koszulLowered3, hfd]
    rw [connectionCoefficient_eq_symbol_repr3, connectionCoefficient_eq_symbol_repr3,
      connectionSymbol_eq_koszul3 D₁.metric C₁ hcomp₁ ht₁ c' hc' hy',
      connectionSymbol_eq_koszul3 D₂.metric C₂ hcomp₂ ht₂ c hc hy,
      hB_eq_on y hy, hkos]
  have hcoeff_pt : ∀ σ i j,
      AtlasChart.connectionCoefficient b₀ c' C₁ s₀ σ i j =
        AtlasChart.connectionCoefficient b₀ c C₂ (ψ s₀) σ i j := by
    intro σ i j
    have h1 := hcoeff_eq_on y₀ hy₀_t σ i j
    have hl₁ : c'.symm y₀ = s₀ := by
      change c'.symm (c' s₀) = s₀
      exact c'.left_inv hs₀_c'
    have hl₂ : c.symm y₀ = ψ s₀ := c.left_inv hψs₀_c
    rwa [hl₁, hl₂] at h1
  have hrate_pt : ∀ a σ i j,
      AtlasChart.connectionCoefficientRate b₀ c' C₁ s₀ a σ i j =
        AtlasChart.connectionCoefficientRate b₀ c C₂ (ψ s₀) a σ i j := by
    intro a σ i j
    unfold AtlasChart.connectionCoefficientRate
    have hev : (fun y => AtlasChart.connectionCoefficient b₀ c' C₁ (c'.symm y) σ i j) =ᶠ[𝓝 y₀]
        (fun y => AtlasChart.connectionCoefficient b₀ c C₂ (c.symm y) σ i j) :=
      Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hy₀_t) fun y hy => hcoeff_eq_on y hy σ i j
    rw [hy₀_eq, hev.fderiv_eq]
  have hric_basis : ∀ i j,
      CurvatureOperator.ricciTensor C₁ hs₁ ht₁ s₀
        (AtlasChart.field c' (b₀ j) s₀) (AtlasChart.field c' (b₀ i) s₀) =
      CurvatureOperator.ricciTensor C₂ hs₂ ht₂ (ψ s₀)
        (AtlasChart.field c (b₀ j) (ψ s₀)) (AtlasChart.field c (b₀ i) (ψ s₀)) := by
    intro i j
    rw [AtlasChart.ricciTensor_basis b₀ c' hc' C₁ hs₁ ht₁ hs₀_c' i j,
      AtlasChart.ricciTensor_basis b₀ c hc C₂ hs₂ ht₂ hψs₀_c i j]
    simp_rw [hcoeff_pt, hrate_pt]
  obtain ⟨bt₁, hbt₁, _⟩ := AtlasChart.tangentBasis_of_chart b₀ c' hc' hs₀_c'
  obtain ⟨bt₂, hbt₂, _⟩ := AtlasChart.tangentBasis_of_chart b₀ c hc hψs₀_c
  let P₁ : TangentSpace I₃ s₀ →ₗ[ℝ] TangentSpace I₃ s₀ →ₗ[ℝ] ℝ :=
    { toFun := fun u => (CurvatureOperator.ricciTensor C₁ hs₁ ht₁ s₀ u).toLinearMap
      map_add' := fun u v => by ext w; simp
      map_smul' := fun r u => by ext w; simp }
  let P₂ : TangentSpace I₃ (ψ s₀) →ₗ[ℝ] TangentSpace I₃ (ψ s₀) →ₗ[ℝ] ℝ :=
    { toFun := fun u => (CurvatureOperator.ricciTensor C₂ hs₂ ht₂ (ψ s₀) u).toLinearMap
      map_add' := fun u v => by ext w; simp
      map_smul' := fun r u => by ext w; simp }
  have htr₁ := (ChartMetricGram.contract_orthonormal D₁.metric s₀ bt₁ b₁ hob₁ P₁).symm
  have htr₂ := (ChartMetricGram.contract_orthonormal D₂.metric (ψ s₀) bt₂ b₂ hob₂ P₂).symm
  change (∑ a, P₁ (b₁ a) (b₁ a)) = ∑ a, P₂ (b₂ a) (b₂ a)
  rw [htr₁, htr₂]
  have hgram_eq : ChartMetricGram.gram D₁.metric s₀ bt₁ =
      ChartMetricGram.gram D₂.metric (ψ s₀) bt₂ := by
    ext i j
    change D₁.metric.form s₀ (bt₁ i) (bt₁ j) = D₂.metric.form (ψ s₀) (bt₂ i) (bt₂ j)
    rw [hbt₁ i, hbt₁ j, hbt₂ i, hbt₂ j]
    have h1 : D₁.metric.form s₀ (AtlasChart.field c' (b₀ i) s₀) (AtlasChart.field c' (b₀ j) s₀) =
        AtlasChart.metricInChart D₁.metric c' y₀ (b₀ i) (b₀ j) := by
      have hl₁ : c'.symm y₀ = s₀ := c'.left_inv hs₀_c'
      change D₁.metric.form s₀ (AtlasChart.field c' (b₀ i) s₀) (AtlasChart.field c' (b₀ j) s₀) =
        D₁.metric.form (c'.symm y₀) (AtlasChart.field c' (b₀ i) (c'.symm y₀))
          (AtlasChart.field c' (b₀ j) (c'.symm y₀))
      rw [hl₁]
    have h2 : D₂.metric.form (ψ s₀) (AtlasChart.field c (b₀ i) (ψ s₀))
          (AtlasChart.field c (b₀ j) (ψ s₀)) =
        AtlasChart.metricInChart D₂.metric c y₀ (b₀ i) (b₀ j) := by
      have hl₂ : c.symm y₀ = ψ s₀ := c.left_inv hψs₀_c
      change D₂.metric.form (ψ s₀) (AtlasChart.field c (b₀ i) (ψ s₀))
          (AtlasChart.field c (b₀ j) (ψ s₀)) =
        D₂.metric.form (c.symm y₀) (AtlasChart.field c (b₀ i) (c.symm y₀))
          (AtlasChart.field c (b₀ j) (c.symm y₀))
      rw [hl₂]
    rw [h1, h2, hB_eq_on y₀ hy₀_t]
  rw [hgram_eq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ * CurvatureOperator.ricciTensor C₁ hs₁ ht₁ s₀ (bt₁ i) (bt₁ j) =
    _ * CurvatureOperator.ricciTensor C₂ hs₂ ht₂ (ψ s₀) (bt₂ i) (bt₂ j)
  rw [hbt₁ i, hbt₁ j, hbt₂ i, hbt₂ j, hric_basis j i]

/-! ### 3. Linear Radial Growth Bound Along an Exterior Ray on a One-Ended AF 3-Manifold -/

/-- Pointwise quadratic upper bound `B v v ≤ (3 / 2) ‖v‖²` whenever `‖B - δ‖ ≤ 1 / 2`. -/
private lemma two_mul_le_three_norm_sq_of_sub_euclidBilin3_le_half
    {B : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ} (hB : ‖B - euclidBilin3‖ ≤ (1 / 2 : ℝ)) (v : Vec3) :
    B v v ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have hdiff : |(B - euclidBilin3) v v| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    calc
      |(B - euclidBilin3) v v| = ‖(B - euclidBilin3) v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(B - euclidBilin3) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ (‖B - euclidBilin3‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
      _ ≤ ((1 / 2 : ℝ) * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg v)) (norm_nonneg v)
      _ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by ring
  have h1 := (abs_le.mp hdiff).2
  have heuc : euclidBilin3 v v = ‖v‖ ^ 2 := by
    change inner ℝ v v = ‖v‖ ^ 2
    exact real_inner_self_eq_norm_sq v
  have hsub : (B - euclidBilin3) v v = B v v - ‖v‖ ^ 2 := by
    simp [heuc]
  linarith

/-- On a one-ended (`E.numEnds = 1`) asymptotically flat 3-manifold `(S, E)`, any smooth Riemannian
isometry `ψ : (S, D₁.metric) ≃ (S, D₂.metric)` maps points along the exterior ray `mkVec3 r 0 0`
into `E.endChart 0` with linear radial upper bound `‖e (ψ (e⁻¹ (mkVec3 r 0 0)))‖ ≤ 3 * r` for
sufficiently large `r`. -/
private lemma exists_linear_radial_upper_bound_on_ray3
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) (hEnds : E.numEnds = 1)
    (D₁ D₂ : AsymptoticallyFlatVacuumData3 E)
    (ψ : S ≃ S) (hψ : ContMDiff I₃ I₃ ∞ ψ) (hψ_symm : ContMDiff I₃ I₃ ∞ ψ.symm)
    (hiso : ∀ (s : S) (u v : TangentSpace I₃ s),
      D₂.toVacuumInitialData.metric.form (ψ s) (mfderiv I₃ I₃ ψ s u) (mfderiv I₃ I₃ ψ s v) =
        D₁.toVacuumInitialData.metric.form s u v)
    (R_target : ℝ) :
    let e := E.endChart ⟨0, E.one_le_numEnds⟩
    ∃ R_thresh : ℝ, R_target ≤ R_thresh ∧ E.R₀ + 1 ≤ R_thresh ∧
      ∀ r : ℝ, R_thresh ≤ r →
        ψ (e.symm (mkVec3 r 0 0)) ∈ e.source ∧
        R_target ≤ ‖e (ψ (e.symm (mkVec3 r 0 0)))‖ ∧
        ‖e (ψ (e.symm (mkVec3 r 0 0)))‖ ≤ 3 * r := by
  dsimp only
  let idx0 : Fin E.numEnds := ⟨0, E.one_le_numEnds⟩
  let e := E.endChart idx0
  have he_mem : e ∈ IsManifold.maximalAtlas I₃ ∞ S := E.endChart_mem idx0
  obtain ⟨C₀₁, hC₀₁_nn, hdec₁⟩ := D₁.end_decay idx0 0
  obtain ⟨C₀₂, hC₀₂_nn, hdec₂⟩ := D₂.end_decay idx0 0
  let R_good : ℝ := max (max R_target (E.R₀ + 1)) (max (2 * C₀₁ + 1) (2 * C₀₂ + 1))
  have hR_good_target : R_target ≤ R_good :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hR_good_R₀ : E.R₀ + 1 ≤ R_good :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hR_good_pos : 0 < R_good := by linarith [E.hR₀_pos]
  have hB₁_half : ∀ y : Vec3, R_good ≤ ‖y‖ →
      ‖chartBilin3 e D₁.toVacuumInitialData.metric.form y - euclidBilin3‖ ≤ (1 / 2 : ℝ) := by
    intro y hy
    have hR₀y : E.R₀ + 1 ≤ ‖y‖ := hR_good_R₀.trans hy
    have h0 := (hdec₁ y hR₀y).1
    simp only [zero_add, pow_one, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.norm_map] at h0
    have hC_le : 2 * C₀₁ + 1 ≤ R_good := le_trans (le_max_left _ _) (le_max_right _ _)
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hR_good_pos hy
    have hmul : ‖y‖ * ‖chartBilin3 e D₁.toVacuumInitialData.metric.form y - euclidBilin3‖ ≤
        ‖y‖ * (1 / 2 : ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul hy_pos
  have hB₂_half : ∀ y : Vec3, R_good ≤ ‖y‖ →
      ‖chartBilin3 e D₂.toVacuumInitialData.metric.form y - euclidBilin3‖ ≤ (1 / 2 : ℝ) := by
    intro y hy
    have hR₀y : E.R₀ + 1 ≤ ‖y‖ := hR_good_R₀.trans hy
    have h0 := (hdec₂ y hR₀y).1
    simp only [zero_add, pow_one, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.norm_map] at h0
    have hC_le : 2 * C₀₂ + 1 ≤ R_good := le_trans (le_max_right _ _) (le_max_right _ _)
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hR_good_pos hy
    have hmul : ‖y‖ * ‖chartBilin3 e D₂.toVacuumInitialData.metric.form y - euclidBilin3‖ ≤
        ‖y‖ * (1 / 2 : ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul hy_pos
  -- Compact exhaustion outside `{‖y‖ > R_good}` on the unique end.
  let K_ann : Set Vec3 := Metric.closedBall (0 : Vec3) R_good \ Metric.ball (0 : Vec3) (E.R₀ + 1)
  have hK_ann_comp : IsCompact K_ann :=
    (isCompact_closedBall (0 : Vec3) R_good).diff Metric.isOpen_ball
  have hK_ann_sub : K_ann ⊆ e.target := by
    intro y ⟨_, hy_nb⟩
    rw [E.endChart_target idx0]
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hy_nb
    change E.R₀ < ‖y‖
    linarith
  have hK_tot_comp : IsCompact (E.core ∪ e.symm '' K_ann) :=
    E.isCompact_core.union (hK_ann_comp.image_of_continuousOn (e.continuousOn_symm.mono hK_ann_sub))
  have hcompl_tot : ∀ q : S, q ∉ E.core ∪ e.symm '' K_ann →
      q ∈ e.source ∧ R_good < ‖e q‖ := by
    intro q hq
    have hq_nc : q ∈ E.coreᶜ := fun hc => hq (Or.inl hc)
    have hu := E.compl_core_subset hq_nc
    rw [mem_iUnion] at hu
    rcases hu with ⟨a, y, hy, rfl⟩
    have ha : a = idx0 := Fin.ext (by omega)
    subst ha
    have hy_t : y ∈ e.target := by
      rw [E.endChart_target idx0]
      change E.R₀ < ‖y‖
      change E.R₀ + 1 < ‖y‖ at hy
      linarith
    have hsrc : e.symm y ∈ e.source := e.map_target hy_t
    have hright : e (e.symm y) = y := e.right_inv hy_t
    refine ⟨hsrc, ?_⟩
    rw [hright]
    by_contra hle
    push Not at hle
    apply hq
    right
    refine ⟨y, ⟨?_, ?_⟩, rfl⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hle
    · simp only [Metric.mem_ball, dist_zero_right, not_lt]
      change E.R₀ + 1 < ‖y‖ at hy
      exact hy.le
  have hK_pre_comp : IsCompact (ψ.symm '' (E.core ∪ e.symm '' K_ann)) :=
    hK_tot_comp.image hψ_symm.continuous
  have hcocomp := E.endChart_cocompact idx0
  rw [hasBasis_cocompact.tendsto_right_iff] at hcocomp
  have hev_x := hcocomp _ hK_pre_comp
  rw [hasBasis_cocompact.eventually_iff] at hev_x
  rcases hev_x with ⟨K_vec, hK_vec_comp, hK_vec_sub⟩
  obtain ⟨R_esc, hR_esc_sub⟩ := hK_vec_comp.isBounded.subset_closedBall (0 : Vec3)
  let R_star : ℝ := max R_good (max R_esc 0 + 1)
  have hR_star_good : R_good ≤ R_star := le_max_left _ _
  have hR_star_esc : R_esc < R_star := by
    have : max R_esc 0 + 1 ≤ R_star := le_max_right _ _
    linarith [le_max_left R_esc 0]
  have hx_escape : ∀ x : Vec3, R_star ≤ ‖x‖ →
      ψ (e.symm x) ∈ e.source ∧ R_good < ‖e (ψ (e.symm x))‖ := by
    intro x hx
    have hx_not_Kvec : x ∉ K_vec := by
      intro hmem
      have hb := hR_esc_sub hmem
      simp only [Metric.mem_closedBall, dist_zero_right] at hb
      linarith
    have hx_not_pre : e.symm x ∉ ψ.symm '' (E.core ∪ e.symm '' K_ann) := hK_vec_sub hx_not_Kvec
    apply hcompl_tot
    intro hmem_tot
    apply hx_not_pre
    exact ⟨ψ (e.symm x), hmem_tot, ψ.symm_apply_apply (e.symm x)⟩
  let x_ray : ℝ → Vec3 := fun r => mkVec3 r 0 0
  have hx_ray_eq : x_ray = fun r : ℝ => r • mkVec3 1 0 0 := by
    ext r i
    fin_cases i <;> simp [x_ray]
  have hx_ray_norm : ∀ r : ℝ, 0 ≤ r → ‖x_ray r‖ = r := by
    intro r hr
    have hsq : ‖x_ray r‖ ^ 2 = r ^ 2 := by
      rw [vec3_norm_sq]
      simp [x_ray]
    nlinarith [norm_nonneg (x_ray r)]
  have hx_ray_deriv : ∀ r : ℝ, HasDerivAt x_ray (mkVec3 1 0 0) r := by
    intro r
    rw [hx_ray_eq]
    simpa using (hasDerivAt_id r).smul_const (mkVec3 1 0 0)
  have hx_ray_cd : ContDiff ℝ ∞ x_ray := by
    rw [hx_ray_eq]
    exact contDiff_id.smul contDiff_const
  have he1_norm : ‖mkVec3 1 0 0‖ = 1 := by
    have hsq : ‖mkVec3 1 0 0‖ ^ 2 = 1 := by
      rw [vec3_norm_sq]; simp
    nlinarith [norm_nonneg (mkVec3 1 0 0)]
  let γ₁ : ℝ → S := fun r => e.symm (x_ray r)
  let γ₂ : ℝ → S := fun r => ψ (γ₁ r)
  let y_ray : ℝ → Vec3 := fun r => e (γ₂ r)
  have hy_deriv_le : ∀ r : ℝ, R_star ≤ r →
      ∃ v' : Vec3, HasDerivAt y_ray v' r ∧ ‖v'‖ ≤ 2 := by
    intro r hr
    have hr_nn : 0 ≤ r := le_of_lt (lt_of_lt_of_le hR_good_pos (hR_star_good.trans hr))
    have hxr_norm : ‖x_ray r‖ = r := hx_ray_norm r hr_nn
    have hxr_good : R_good ≤ ‖x_ray r‖ := hxr_norm.symm ▸ hR_star_good.trans hr
    have hxr_tgt : x_ray r ∈ e.target := by
      rw [E.endChart_target idx0]
      change E.R₀ < ‖x_ray r‖
      linarith [hR_good_R₀]
    have hγ₁_src : γ₁ r ∈ e.source := e.map_target hxr_tgt
    have hγ₂_esc := hx_escape (x_ray r) (hxr_norm.symm ▸ hr)
    have hγ₁_sm' : ContMDiffAt 𝓘(ℝ, ℝ) I₃ ∞ γ₁ r :=
      (contMDiffAt_symm_of_mem_maximalAtlas he_mem hxr_tgt).comp r hx_ray_cd.contDiffAt.contMDiffAt
    have hγ₂_sm : ContMDiffAt 𝓘(ℝ, ℝ) I₃ ∞ γ₂ r := (hψ (γ₁ r)).comp r hγ₁_sm'
    let w₂ : Vec3 := GeodesicExponential.chartVelocity (E := Vec3) e γ₂ r
    have hy_hd : HasDerivAt y_ray w₂ r :=
      chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas he_mem hγ₂_esc.1) hγ₂_sm
    refine ⟨w₂, hy_hd, ?_⟩
    let w₁ : Vec3 := GeodesicExponential.chartVelocity (E := Vec3) e γ₁ r
    have hw₁_hd : HasDerivAt (fun s => e (γ₁ s)) w₁ r :=
      chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas he_mem hγ₁_src) hγ₁_sm'
    have heγ₁_ev : (fun s => e (γ₁ s)) =ᶠ[𝓝 r] x_ray := by
      filter_upwards [hx_ray_cd.continuous.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds hxr_tgt)] with s hs
      exact e.right_inv hs
    have hw₁_eq : w₁ = mkVec3 1 0 0 :=
      (hw₁_hd.congr_of_eventuallyEq heγ₁_ev.symm).unique (hx_ray_deriv r)
    have hvel_ψ : curveVelocity (I := I₃) γ₂ r =
        mfderiv I₃ I₃ ψ (γ₁ r) (curveVelocity (I := I₃) γ₁ r) := by
      let one_r : TangentSpace 𝓘(ℝ, ℝ) r := (1 : ℝ)
      change mfderiv 𝓘(ℝ, ℝ) I₃ ((ψ : S → S) ∘ γ₁) r one_r =
        mfderiv I₃ I₃ ψ (γ₁ r) (mfderiv 𝓘(ℝ, ℝ) I₃ γ₁ r one_r)
      exact mfderiv_comp_apply r ((hψ (γ₁ r)).mdifferentiableAt (by simp))
        (hγ₁_sm'.mdifferentiableAt (by simp)) one_r
    have hg_eq :
        chartBilin3 e D₂.toVacuumInitialData.metric.form (y_ray r) w₂ w₂ =
          chartBilin3 e D₁.toVacuumInitialData.metric.form (x_ray r) w₁ w₁ := by
      rw [chartBilin3_chartVelocity_eq D₂.toVacuumInitialData.metric e he_mem hγ₂_esc.1,
        hvel_ψ, hiso (γ₁ r),
        ← chartBilin3_chartVelocity_eq D₁.toVacuumInitialData.metric e he_mem hγ₁_src,
        show e (γ₁ r) = x_ray r from e.right_inv hxr_tgt]
    have hw₂_sq : ‖w₂‖ ^ 2 ≤ 3 := by
      calc
        ‖w₂‖ ^ 2 ≤ 2 * chartBilin3 e D₂.toVacuumInitialData.metric.form (y_ray r) w₂ w₂ :=
          norm_sq_le_two_mul_of_sub_euclidBilin3_le_half (hB₂_half (y_ray r) hγ₂_esc.2.le) w₂
        _ = 2 * chartBilin3 e D₁.toVacuumInitialData.metric.form (x_ray r) w₁ w₁ := by rw [hg_eq]
        _ ≤ 2 * ((3 / 2 : ℝ) * ‖w₁‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (two_mul_le_three_norm_sq_of_sub_euclidBilin3_le_half (hB₁_half (x_ray r) hxr_good) w₁)
            (by positivity)
        _ = 3 := by rw [hw₁_eq, he1_norm]; ring
    nlinarith [norm_nonneg w₂]
  let C_shift : ℝ := max 1 ‖y_ray R_star‖
  let R_thresh : ℝ := max R_star C_shift
  refine ⟨R_thresh, (hR_good_target.trans hR_star_good).trans (le_max_left _ _),
    (hR_good_R₀.trans hR_star_good).trans (le_max_left _ _), ?_⟩
  intro r hr
  have hr_star : R_star ≤ r := (le_max_left _ _).trans hr
  have hr_shift : C_shift ≤ r := (le_max_right _ _).trans hr
  have hr_nn : 0 ≤ r := le_of_lt (lt_of_lt_of_le hR_good_pos (hR_star_good.trans hr_star))
  have hesc := hx_escape (x_ray r) ((hx_ray_norm r hr_nn).symm ▸ hr_star)
  refine ⟨hesc.1, hR_good_target.trans hesc.2.le, ?_⟩
  have hmvt : ‖y_ray r - y_ray R_star‖ ≤ 2 * (r - R_star) := by
    let y_deriv : ℝ → Vec3 := fun t =>
      if ht : R_star ≤ t then Classical.choose (hy_deriv_le t ht) else 0
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := y_ray) (f' := y_deriv) (C := 2) (s := Set.Ici R_star)
      (fun t ht => by
        have ht' : R_star ≤ t := ht
        simpa only [y_deriv, ht', ↓reduceDIte] using
          (Classical.choose_spec (hy_deriv_le t ht')).1.hasDerivWithinAt)
      (fun t ht => by
        have ht' : R_star ≤ t := ht
        simpa only [y_deriv, ht', ↓reduceDIte] using
          (Classical.choose_spec (hy_deriv_le t ht')).2)
      (convex_Ici R_star) (Set.self_mem_Ici) hr_star
    have hnorm_sub : ‖r - R_star‖ = r - R_star := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr_star)]
    rwa [hnorm_sub] at hmv
  have htri : ‖y_ray r‖ ≤ ‖y_ray R_star‖ + ‖y_ray r - y_ray R_star‖ := by
    have h1 := norm_add_le (y_ray R_star) (y_ray r - y_ray R_star)
    simpa using h1
  have hR_star_pos : 0 < R_star := lt_of_lt_of_le hR_good_pos hR_star_good
  have hC_ge : ‖y_ray R_star‖ ≤ C_shift := le_max_right _ _
  linarith

/-! ### 4. Main Theorem: `not_areRiemannianIsometric3_of_scalarCurvature_power` -/

/-- Auxiliary strict inequality `p₂ < p₁` case of `not_areRiemannianIsometric3_of_scalarCurvature_power`. -/
private lemma not_isometric_of_lt_power3
    {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
    (E : AsymptoticallyFlatStructure3 S) (hEnds : E.numEnds = 1)
    (D₁ D₂ : AsymptoticallyFlatVacuumData3 E)
    {p₁ p₂ R₁ c₁ C₁ R₂ c₂ C₂ : ℝ}
    (hb₁ : HasVacuumScalarCurvatureBoundsOnEnd3 E D₁ p₁ R₁ c₁ C₁)
    (hb₂ : HasVacuumScalarCurvatureBoundsOnEnd3 E D₂ p₂ R₂ c₂ C₂)
    (hlt : p₂ < p₁) :
    ¬ AreRiemannianIsometric3
        D₁.toVacuumInitialData.metric D₂.toVacuumInitialData.metric := by
  rintro ⟨ψ, hψ, hψ_symm, hiso⟩
  rcases hb₁ with ⟨hp₁_pos, hR₁_ge, hc₁_pos, hc₁_le, hcurv₁⟩
  rcases hb₂ with ⟨hp₂_pos, hR₂_ge, hc₂_pos, _, hcurv₂⟩
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hc₁_pos hc₁_le
  let e := E.endChart ⟨0, E.one_le_numEnds⟩
  obtain ⟨R_thresh, hRt_ge, hRt_R₀, hray⟩ :=
    exists_linear_radial_upper_bound_on_ray3 E hEnds D₁ D₂ ψ hψ hψ_symm hiso (max R₁ R₂)
  have hRt_R₁ : R₁ ≤ R_thresh := (le_max_left R₁ R₂).trans hRt_ge
  have hRt_R₂ : R₂ ≤ R_thresh := (le_max_right R₁ R₂).trans hRt_ge
  have hRt_pos : 0 < R_thresh := by linarith [E.hR₀_pos]
  let δ : ℝ := p₁ - p₂
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  let K_const : ℝ := c₂ * (3 : ℝ) ^ (-p₂)
  have hK_pos : 0 < K_const := mul_pos hc₂_pos (Real.rpow_pos_of_pos (by norm_num) (-p₂))
  let r_big : ℝ := max R_thresh (((C₁ + 1) / K_const) ^ (1 / δ) + 1)
  have hr_ge_Rt : R_thresh ≤ r_big := le_max_left _ _
  have hr_pos : 0 < r_big := lt_of_lt_of_le hRt_pos hr_ge_Rt
  obtain ⟨hψ_src, hy_ge_max, hy_le_3r⟩ := hray r_big hr_ge_Rt
  let x := mkVec3 r_big 0 0
  have hx_norm : ‖x‖ = r_big := by
    have hsq : ‖x‖ ^ 2 = r_big ^ 2 := by rw [vec3_norm_sq]; simp [x]
    nlinarith [norm_nonneg x]
  let y := e (ψ (e.symm x))
  have hy_ge_R₂ : R₂ ≤ ‖y‖ := (le_max_right R₁ R₂).trans hy_ge_max
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by linarith [E.hR₀_pos]) hy_ge_R₂
  have hx_ge_R₁ : R₁ ≤ ‖x‖ := hx_norm.symm ▸ (hRt_R₁.trans hr_ge_Rt)
  obtain ⟨b₁, hob₁, _, hhi₁⟩ := hcurv₁ x hx_ge_R₁
  obtain ⟨b₂, hob₂, hlo₂, _⟩ := hcurv₂ y hy_ge_R₂
  have hsymm_y : e.symm y = ψ (e.symm x) := e.left_inv hψ_src
  -- Transport `b₂` along `hsymm_y : e.symm y = ψ (e.symm x)`.
  have hR_eq :
      (∑ i, ∑ j, (D₁.toVacuumInitialData.second (e.symm x) (b₁ i) (b₁ j)) ^ 2) -
        (D₁.toVacuumInitialData.metric.meanCurvature D₁.toVacuumInitialData.second (e.symm x)) ^ 2 =
      (∑ i, ∑ j, (D₂.toVacuumInitialData.second (e.symm y) (b₂ i) (b₂ j)) ^ 2) -
        (D₂.toVacuumInitialData.metric.meanCurvature D₂.toVacuumInitialData.second (e.symm y)) ^ 2 := by
    have hgen : ∀ (q : S) (hq : q = ψ (e.symm x))
        (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I₃ q))) ℝ (TangentSpace I₃ q)),
        (∀ i j, D₂.toVacuumInitialData.metric.form q (b i) (b j) = if i = j then 1 else 0) →
        (∑ i, ∑ j, (D₁.toVacuumInitialData.second (e.symm x) (b₁ i) (b₁ j)) ^ 2) -
          (D₁.toVacuumInitialData.metric.meanCurvature D₁.toVacuumInitialData.second (e.symm x)) ^ 2 =
        (∑ i, ∑ j, (D₂.toVacuumInitialData.second q (b i) (b j)) ^ 2) -
          (D₂.toVacuumInitialData.metric.meanCurvature D₂.toVacuumInitialData.second q) ^ 2 := by
      rintro _ rfl b hob
      exact vacuumScalarCurvature_eq_of_isometry3 D₁.toVacuumInitialData D₂.toVacuumInitialData
        ψ hψ hψ_symm hiso (e.symm x) b₁ hob₁ b hob
    exact hgen (e.symm y) hsymm_y b₂ hob₂
  have hineq : c₂ * ‖y‖ ^ (-p₂) ≤ C₁ * r_big ^ (-p₁) := by
    rw [← hx_norm]
    linarith [hlo₂, hhi₁, hR_eq]
  have hy_pow_ge : (3 * r_big) ^ (-p₂) ≤ ‖y‖ ^ (-p₂) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hy_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos p₂)
      (Real.rpow_le_rpow hy_pos.le hy_le_3r hp₂_pos.le)
  have hmul_3r : (3 * r_big) ^ (-p₂) = (3 : ℝ) ^ (-p₂) * r_big ^ (-p₂) :=
    Real.mul_rpow (by norm_num) hr_pos.le
  have hbound₁ : K_const * r_big ^ (-p₂) ≤ C₁ * r_big ^ (-p₁) := by
    have h1 : c₂ * (3 * r_big) ^ (-p₂) ≤ c₂ * ‖y‖ ^ (-p₂) :=
      mul_le_mul_of_nonneg_left hy_pow_ge hc₂_pos.le
    rw [hmul_3r, ← mul_assoc] at h1
    exact h1.trans hineq
  have hrp₁_pos : 0 < r_big ^ p₁ := Real.rpow_pos_of_pos hr_pos p₁
  have hbound₂ : K_const * r_big ^ δ ≤ C₁ := by
    have hmul := mul_le_mul_of_nonneg_right hbound₁ hrp₁_pos.le
    have hleft : K_const * r_big ^ (-p₂) * r_big ^ p₁ = K_const * r_big ^ δ := by
      rw [mul_assoc, ← Real.rpow_add hr_pos]
      have : -p₂ + p₁ = δ := by dsimp [δ]; ring
      rw [this]
    have hright : C₁ * r_big ^ (-p₁) * r_big ^ p₁ = C₁ := by
      rw [mul_assoc, ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    rwa [hleft, hright] at hmul
  have hr_gt_pow : ((C₁ + 1) / K_const) ^ (1 / δ) < r_big := by
    have : ((C₁ + 1) / K_const) ^ (1 / δ) + 1 ≤ r_big := le_max_right _ _
    linarith
  have hbase_pos : 0 < (C₁ + 1) / K_const := div_pos (by linarith) hK_pos
  have hr_δ_gt : (C₁ + 1) / K_const < r_big ^ δ := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_pos.le _) hr_gt_pow hδ_pos
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at h1
    exact h1
  have hK_gt : C₁ + 1 < K_const * r_big ^ δ := by
    have h1 := (div_lt_iff₀ hK_pos).mp hr_δ_gt
    linarith
  linarith

/-- **Pairwise Riemannian Non-Isometry Theorem (`ScalarCurvaturePowerNonIsometry3`)**:
Two one-ended asymptotically flat 3D Einstein vacuum initial data sets whose exterior scalar
curvatures decay at distinct positive power rates `p₁ ≠ p₂` on `E.endChart 0` have globally
non-isometric Riemannian 3-metrics. -/
public theorem not_areRiemannianIsometric3_of_scalarCurvature_power :
    ScalarCurvaturePowerNonIsometry3 := by
  intro S _ _ _ _ _ _ _ E hEnds D₁ D₂ p₁ p₂ R₁ c₁ C₁ R₂ c₂ C₂ hb₁ hb₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · intro hiso
    exact not_isometric_of_lt_power3 E hEnds D₂ D₁ hb₂ hb₁ hlt hiso.symm
  · exact not_isometric_of_lt_power3 E hEnds D₁ D₂ hb₁ hb₂ hgt

end TruthMines.Results.CompactPastVacuumCauchyHorizon
