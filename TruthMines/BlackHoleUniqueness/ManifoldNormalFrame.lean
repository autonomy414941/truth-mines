module

public import TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
public import TruthMines.Core.Geometry.Lorentzian.ChartIndex
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Point-normal tangent frames for a smooth real four-manifold

A prescribed tangent value extends to a smooth field with zero whole covariant
derivative at the chosen point. A frame made this way need not be orthonormal
nearby; the full Gram matrix varies there, with zero first derivative at
the base point. This permits genuine first-order changes of frame.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
namespace TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- A freely prescribed tangent vector has a local smooth extension with
vanishing *entire* covariant derivative at the chosen point. This does not
assume local parallel fields on a curved manifold. -/
theorem exists_normal_extension (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source) (u : TangentSpace I₄ p) :
    ∃ X : PseudoRiemannianMetric.TangentField I₄ M, X p = u ∧ D X p = 0 ∧
      ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) c.source := by
  classical
  let s := fun n : Fin 4 => AtlasChart.field c (basisVec4 n)
  let v := mvfderiv I₄ c p u
  let G := christoffel4 (metricInChart4 g c) (c p)
  let C := fun a i : Fin 4 => ∑ k : Fin 4, G a i k * v k
  let A (a : Fin 4) : Vec4 →L[ℝ] ℝ := ∑ i : Fin 4, C a i • (EuclideanSpace.proj i : Vec4 →L[ℝ] ℝ)
  let co (a : Fin 4) (q : M) := v a - A a (c q - c p)
  let X : PseudoRiemannianMetric.TangentField I₄ M := fun q => ∑ i : Fin 4, co i q • s i q
  have ce (a : Fin 4) : co a p = v a := by simp [co]
  have basis (i a : Fin 4) : (EuclideanSpace.proj a) (basisVec4 i) = if a = i then (1:ℝ) else 0 := basisVec4_apply i a
  have ac (a i : Fin 4) : A a (basisVec4 i) = C a i := by
    simp [A,sum_apply,smul_apply,basis]
  have csm (a : Fin 4) (q : M) (hq : q ∈ c.source) : ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (co a) q := by
    have ec := contMDiffAt_of_mem_maximalAtlas hc hq
    exact contMDiffAt_const.sub ((A a).contDiff.contMDiff.contMDiffAt.comp q (ec.sub contMDiffAt_const))
  have sx : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) c.source := by
    intro q hq
    apply ContMDiffWithinAt.sum_section (s := Finset.univ) (t := fun j => co j • s j)
    intro j _
    exact (csm j q hq).contMDiffWithinAt.smul_section (AtlasChart.field_smooth c hc (basisVec4 j) hq).contMDiffWithinAt
  have xv : X p = u := by
    change (∑ n : Fin 4, co n p • s n p) = u
    apply Eq.trans _ (chartFrameExpansion c hc hp u).symm
    exact Finset.sum_congr rfl fun n _ => congrArg (fun r : ℝ => r • s n p) (ce n)
  have vel (q : M) (hq : q ∈ c.source) (a : Fin 4) : AtlasConnection.coordinateVelocity c X q a = co a q := by
    let L : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj a
    change L (mvfderiv I₄ c q (∑ n : Fin 4, co n q • s n q)) = _
    have push (n : Fin 4) : mvfderiv I₄ c q (s n q) = basisVec4 n := AtlasChart.push_field c hc _ hq
    simp only [map_sum,map_smul,push]
    simp [L,basis]
  have deriv (a i : Fin 4) : mvfderiv I₄ (fun q => AtlasConnection.coordinateVelocity c X q a) p (s i p) = -C a i := by
    let F : M → ℝ := fun q => AtlasConnection.coordinateVelocity c X q a
    have eq : (fun z => F (c.symm z)) =ᶠ[𝓝 (c p)] fun z => v a - A a (z - c p) := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with z hz
      change AtlasConnection.coordinateVelocity c X (c.symm z) a = _
      rw [vel _ (c.map_target hz)]
      simp only [co,c.right_inv hz]
    have dd : HasFDerivAt (fun z : Vec4 => v a - A a (z - c p))
        (0 - (A a).comp (ContinuousLinearMap.id ℝ Vec4)) (c p) :=
      (hasFDerivAt_const (v a) (c p)).sub
        ((A a).hasFDerivAt.comp (c p) ((hasFDerivAt_id (c p)).sub_const (c p)))
    calc
      _ = fderiv ℝ (fun z => F (c.symm z)) (c p) (basisVec4 i) := AtlasChart.rate c hc hp F _
      _ = _ := by rw [eq.fderiv_eq,dd.fderiv]; simp [ac]
  have dx := ((sx p hp).contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have zero (i : Fin 4) : D X p (s i p) = 0 := by
    obtain ⟨J,hJ⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hp
    apply J.injective
    rw [map_zero]
    ext a
    change (J.toContinuousLinearMap (D X p (s i p))) a = 0
    rw [hJ,covariant_action_chart_component g D hg ht c hc hp X dx]
    rw [deriv]
    have sum : (∑ n : Fin 4, G a i n * AtlasConnection.coordinateVelocity c X p n) = C a i := by
      apply Finset.sum_congr rfl
      intro n _
      rw [vel p hp,ce]
    change -C a i + (∑ n : Fin 4, G a i n * AtlasConnection.coordinateVelocity c X p n) = 0
    rw [sum,neg_add_cancel]
  refine ⟨X,xv,?_,sx⟩
  apply ContinuousLinearMap.ext
  intro t
  rw [chartFrameExpansion c hc hp t,map_sum]
  have z (n : Fin 4) : D X p (AtlasChart.field c (basisVec4 n) p) = 0 := zero n
  simp only [map_smul,z,smul_zero,Finset.sum_const_zero,zero_apply]

/-- A normal pair of extensions makes the whole metric first jet vanish. -/
theorem pairField_zero_firstJet (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D)
    {p : M} (X Y : PseudoRiemannianMetric.TangentField I₄ M)
    (hX : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X q)) p) (hY : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y q)) p)
    (zX : D X p = 0) (zY : D Y p = 0) : HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (g.pairField X Y) p 0 := by
  have z : mfderiv I₄ 𝓘(ℝ,ℝ) (g.pairField X Y) p = 0 := by
    ext t
    simpa [zX,zY] using hg p X Y hX hY t
  rw [←z]
  exact (g.pairField_mdifferentiableAt X Y p hX hY).hasMFDerivAt

open scoped Matrix.Norms.Operator
local notation "Mat₄" => Matrix (Fin 4) (Fin 4) ℝ

omit [IsManifold I₄ ∞ M] in
private theorem matrix_zero_jet {p : M} (G : M → Mat₄)
    (h : ∀ i j : Fin 4, HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (fun q => G q i j) p 0) :
    HasMFDerivAt I₄ 𝓘(ℝ,Mat₄) G p 0 := by
  classical
  let u (i j : Fin 4) : ℝ →L[ℝ] Mat₄ :=
    (Matrix.singleLinearMap ℝ i j : ℝ →ₗ[ℝ] Mat₄).toContinuousLinearMap
  let f (i j : Fin 4) : M → Mat₄ := fun q => u i j (G q i j)
  have part (i j : Fin 4) : HasMFDerivAt I₄ 𝓘(ℝ,Mat₄) (f i j) p 0 := by
    simpa [f,Function.comp_def] using ((u i j).hasFDerivAt.hasMFDerivAt.comp p (h i j))
  have row (i : Fin 4) : HasMFDerivAt I₄ 𝓘(ℝ,Mat₄) (∑ j : Fin 4, f i j) p 0 := by
    simpa only [Finset.sum_const_zero] using
      (HasMFDerivAt.sum (t := Finset.univ) (f := f i) (f' := fun _ => 0) (fun j _ => part i j))
  have all : HasMFDerivAt I₄ 𝓘(ℝ,Mat₄) (∑ i : Fin 4, ∑ j : Fin 4, f i j) p 0 := by
    simpa only [Finset.sum_const_zero] using
      (HasMFDerivAt.sum (t := Finset.univ) (f := fun i => ∑ j : Fin 4, f i j)
        (f' := fun _ => 0) (fun i _ => row i))
  have e : (∑ i : Fin 4, ∑ j : Fin 4, f i j) = G := by
    funext q
    simp only [Finset.sum_apply]
    exact (Matrix.matrix_eq_sum_single (G q)).symm
  rwa [e] at all

omit [IsManifold I₄ ∞ M] in
theorem inverse_matrix_zero_jet {p : M} (G : M → Mat₄) (hu : IsUnit (G p))
    (h : ∀ i j : Fin 4, HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (fun q => G q i j) p 0)
    (i j : Fin 4) : HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (fun q => (G q)⁻¹ i j) p 0 := by
  have f := matrix_zero_jet G h
  have v : DifferentiableAt ℝ (Ring.inverse : Mat₄ → Mat₄) (G p) := differentiableAt_inverse hu
  have iv : HasMFDerivAt I₄ 𝓘(ℝ,Mat₄) (fun q => (G q)⁻¹) p 0 := by
    have e : (fun q : M => (G q)⁻¹) = fun q : M => Ring.inverse (G q) := funext fun q => Matrix.nonsing_inv_eq_ringInverse (G q)
    rw [e]
    simpa only [Function.comp_def,ContinuousLinearMap.comp_zero] using
      (v.hasFDerivAt.hasMFDerivAt.comp p f)
  let proj : Mat₄ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j : Mat₄ →ₗ[ℝ] ℝ).toContinuousLinearMap
  change HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (fun q => proj ((G q)⁻¹)) p 0
  simpa only [Function.comp_def,ContinuousLinearMap.comp_zero] using (proj.hasFDerivAt.hasMFDerivAt.comp p iv)



/-- No multiplication/differentiation of a frame identity valid at just one
point: the columns remain a genuine basis nearby, and the inverse Gram matrix
may vary there, but its first jet vanishes at the base point. -/
theorem moving_frame_metric (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D)
    {p : M} (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (F : Fin 4 → PseudoRiemannianMetric.TangentField I₄ M)
    (hb : ∀ i, F i p = b i)
    (hf : ∀ i, MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (F i q)) p)
    (hz : ∀ i, D (F i) p = 0) :
    let G : M → Mat₄ := fun q i j => g.form q (F i q) (F j q)
    (∀ᶠ q in 𝓝 p, ∃ B : Module.Basis (Fin 4) ℝ (TangentSpace I₄ q), ∀ i, B i = F i q) ∧
      ∀ i j : Fin 4, HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (fun q => (G q)⁻¹ i j) p 0 := by
  classical
  let G : M → Mat₄ := fun q i j => g.form q (F i q) (F j q)
  have ge : G p = ChartMetricGram.gram g p b := by
    ext i j
    simp [G,ChartMetricGram.gram,hb]
  have unit : IsUnit (G p) := ge ▸ ChartMetricGram.gram_unit g p b
  have entries (i j : Fin 4) : HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (fun q => G q i j) p 0 :=
    pairField_zero_firstJet g D hg (F i) (F j) (hf i) (hf j) (hz i) (hz j)
  refine ⟨?_, inverse_matrix_zero_jet G unit entries⟩
  have detp : (G p).det ≠ 0 := (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp unit))
  have cont : ContinuousAt (fun q => (G q).det) p :=
    ((continuous_id.matrix_det : Continuous (fun A : Mat₄ => A.det)).continuousAt.comp (matrix_zero_jet G entries).continuousAt)
  filter_upwards [cont.eventually_ne detp] with q hq
  let L : TangentSpace I₄ q →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.pi fun i => (g.form q (F i q)).toLinearMap
  have ind : LinearIndependent ℝ (fun i => F i q) :=
    LinearIndependent.of_comp L (Matrix.linearIndependent_cols_of_det_ne_zero hq)
  have dimq : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I₄ q) := by
    change Fintype.card (Fin 4) = Module.finrank ℝ Vec4
    simp [Vec4]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank ind dimq,fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ind dimq) i⟩



end TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
