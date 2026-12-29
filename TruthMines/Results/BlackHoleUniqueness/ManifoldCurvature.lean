module

public import TruthMines.Results.BlackHoleUniqueness.ManifoldConnection
public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor
import Mathlib.Tactic.Ring

/-!
# Intrinsic curvature and the actual four-dimensional chart convention

A locally smooth Levi–Civita connection is obtained unconditionally from the intrinsic metric. Its curvature and its contracted Ricci tensor agree with the existing coordinates on every maximal-atlas chart.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open scoped Matrix
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness.ManifoldConnection
namespace TruthMines.BlackHoleUniqueness.ManifoldCurvature
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- Verified local regularity of the canonical connection, in the type
used by Mathlib, on every open subset, including non-global field germs. -/
theorem leviCivita_contMDiffOn (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (U : Set M) (hU : IsOpen U) : ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U :=
  smooth_of_chart_symbols4_on_open g D
    (fun c hc p hp => connectionComponent4_eq_christoffel4 g D hg ht c hc hp) U hU

private theorem along_smooth_on_open (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    {U : Set M} (hU : IsOpen U) (X Y : PseudoRiemannianMetric.TangentField I₄ M)
    (hX : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) U)
    (hY : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Y q)) U) :
    ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (along D X Y q)) U :=
  ((leviCivita_contMDiffOn g D hg ht U hU).contMDiff (σ := Y) hY).clm_bundle_apply hX

/-- Scalar expansion of the existing bilinear Christoffel field with arbitrary
differentiated vector and a coordinate direction; the slots agree with riemann4. -/
private theorem symbolMap4_direction_basis (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (p : M)
    (w : Vec4) (i k : Fin 4) :
    (symbolMap4 g c p w (basisVec4 i)) k =
      ∑ j : Fin 4, christoffel4 (metricInChart4 g c) (c p) k i j * w j := by
  classical
  let F : Vec4 →L[ℝ] Vec4 →L[ℝ] Vec4 := symbolMap4 g c p
  conv_lhs => rw [vec4_eq_sum_basisVec4 w]
  simp only [map_sum,map_smul,sum_apply,smul_apply]
  change (EuclideanSpace.proj k) (∑ j, w j • F (basisVec4 j) (basisVec4 i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change w j * (symbolMap4 g c p (basisVec4 j) (basisVec4 i)) k = _
  rw [symbolMap4_basis,mul_comm]

private theorem push_covariant_action (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I₄ M)
    (hY : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y q)) p) (u : Vec4) :
    mvfderiv I₄ c p (D Y p (AtlasChart.field c u p)) =
      mvfderiv I₄ (AtlasConnection.coordinateVelocity c Y) p (AtlasChart.field c u p) +
      symbolMap4 g c p (AtlasConnection.coordinateVelocity c Y p) u := by
  rw [connection_eq_symbol_chart g D (fun c hc p hp => connectionComponent4_eq_christoffel4 g D hg ht c hc hp) c hc hp Y hY]
  unfold AtlasConnection.connectionFromCoefficients
  simp only [ContinuousLinearMap.comp_apply,add_apply]
  rw [(AtlasConnection.mvfderiv_chart_isInvertible c hc hp).self_apply_inverse,
    show mvfderiv I₄ c p (AtlasChart.field c u p) = u from AtlasChart.push_field c hc u hp]

private theorem projected_velocity_derivative (F : M → Vec4) (p : M)
    (hF : MDifferentiableAt I₄ I₄ F p) (v : TangentSpace I₄ p) (k : Fin 4) :
    (mvfderiv I₄ F p v) k = mvfderiv I₄ (fun q => F q k) p v := by
  let L : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj k
  have hL : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) L (F p) := L.differentiableAt.mdifferentiableAt
  change L (mvfderiv I₄ F p v) = mvfderiv I₄ (L ∘ F) p v
  rw [mvfderiv_comp p hL hF,ContinuousLinearMap.comp_apply,mvfderiv_eq_fderiv]
  rw [L.fderiv]
  rfl

/-- For an arbitrary differentiable tangent field, the genuine covariant
derivative in a coordinate direction has the ordinary component derivative
plus the physical Christoffel action. This single rule is used for both the
curvature and its covariant derivative. -/
theorem covariant_action_chart_component (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source) (Y : PseudoRiemannianMetric.TangentField I₄ M)
    (hY : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y q)) p)
    (i k : Fin 4) :
    (mvfderiv I₄ c p (D Y p (AtlasChart.field c (basisVec4 i) p))) k =
      mvfderiv I₄ (fun q => AtlasConnection.coordinateVelocity c Y q k) p
        (AtlasChart.field c (basisVec4 i) p) +
      ∑ j : Fin 4, christoffel4 (metricInChart4 g c) (c p) k i j *
        AtlasConnection.coordinateVelocity c Y p j := by
  let F := AtlasConnection.coordinateVelocity c Y
  let L : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj k
  have hF := AtlasConnection.coordinateVelocity_mdifferentiable c hc hp Y hY
  have h := congrArg L (push_covariant_action g D hg ht c hc hp Y hY (basisVec4 i))
  rw [map_add] at h
  calc
    _ = (mvfderiv I₄ F p (AtlasChart.field c (basisVec4 i) p)) k +
        (symbolMap4 g c p (F p) (basisVec4 i)) k := h
    _ = _ := by rw [projected_velocity_derivative F p hF _ k,symbolMap4_direction_basis]

private theorem chart_derivative_connection_component (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (μ ν ρ σ : Fin 4) :
    mvfderiv I₄ (fun q => connectionComponent4 D c q σ ν ρ) p
      (AtlasChart.field c (basisVec4 μ) p) =
      pderiv4 μ (fun z => christoffel4 (metricInChart4 g c) z σ ν ρ) (c p) := by
  let F := fun q => connectionComponent4 D c q σ ν ρ
  have eq : (fun z => F (c.symm z)) =ᶠ[𝓝 (c p)] fun z => christoffel4 (metricInChart4 g c) z σ ν ρ := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with z hz
    dsimp [F]
    rw [connectionComponent4_eq_christoffel4 g D hg ht c hc (c.map_target hz),c.right_inv hz]
  calc
    (mvfderiv I₄ F p) (AtlasChart.field c (basisVec4 μ) p) =
      fderiv ℝ (fun z => F (c.symm z)) (c p) (basisVec4 μ) := AtlasChart.rate c hc hp F _
    _ = _ := by unfold pderiv4; rw [eq.fderiv_eq]

private theorem iterated_frame_connection_component (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (σ ρ μ ν : Fin 4) :
    (mvfderiv I₄ c p (along D (AtlasChart.field c (basisVec4 μ))
      (along D (AtlasChart.field c (basisVec4 ν)) (AtlasChart.field c (basisVec4 ρ))) p)) σ =
      pderiv4 μ (fun z => christoffel4 (metricInChart4 g c) z σ ν ρ) (c p) +
      ∑ a : Fin 4, christoffel4 (metricInChart4 g c) (c p) σ μ a * christoffel4 (metricInChart4 g c) (c p) a ν ρ := by
  let s := fun i : Fin 4 => AtlasChart.field c (basisVec4 i)
  let W := along D (s ν) (s ρ)
  have hs (i : Fin 4) : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (s i q)) c.source :=
    fun q hq => (AtlasChart.field_smooth c hc (basisVec4 i) hq).contMDiffWithinAt
  have hW : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (W q)) p :=
    ((along_smooth_on_open g D hg ht c.open_source (s ν) (s ρ) (hs ν) (hs ρ) p hp).contMDiffAt
      (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  rw [show (mvfderiv I₄ c p (along D (s μ) W p)) σ =
      mvfderiv I₄ (fun q => AtlasConnection.coordinateVelocity c W q σ) p (s μ p) +
      ∑ a : Fin 4, christoffel4 (metricInChart4 g c) (c p) σ μ a *
        AtlasConnection.coordinateVelocity c W p a from
    covariant_action_chart_component g D hg ht c hc hp W hW μ σ]
  change mvfderiv I₄ (fun q => connectionComponent4 D c q σ ν ρ) p (AtlasChart.field c (basisVec4 μ) p) + _ = _
  rw [chart_derivative_connection_component g D hg ht c hc hp μ ν ρ σ]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change _ * connectionComponent4 D c p a ν ρ = _
  rw [connectionComponent4_eq_christoffel4 g D hg ht c hc hp]

/-- Real chart components of the intrinsic curvature operator, with the exact
application convention R^σ_{ρμν}, not its negative. -/
theorem curvature_operator_eq_riemann4 (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (σ ρ μ ν : Fin 4) :
    (mvfderiv I₄ c p (curvature D (AtlasChart.field c (basisVec4 μ))
      (AtlasChart.field c (basisVec4 ν)) (AtlasChart.field c (basisVec4 ρ)) p)) σ =
        riemann4 (metricInChart4 g c) (c p) σ ρ μ ν := by
  let s := fun i : Fin 4 => AtlasChart.field c (basisVec4 i)
  let J := mvfderiv I₄ c p
  let L : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj σ
  change L (J (along D (s μ) (along D (s ν) (s ρ)) p - along D (s ν) (along D (s μ) (s ρ)) p -
    D (s ρ) p (VectorField.mlieBracket I₄ (s μ) (s ν) p))) = _
  rw [show VectorField.mlieBracket I₄ (s μ) (s ν) p = 0 from AtlasChart.field_bracket c hc _ _ hp,
    map_zero,sub_zero,map_sub,map_sub]
  change (mvfderiv I₄ c p (along D (s μ) (along D (s ν) (s ρ)) p)) σ -
    (mvfderiv I₄ c p (along D (s ν) (along D (s μ) (s ρ)) p)) σ = _
  rw [iterated_frame_connection_component g D hg ht c hc hp σ ρ μ ν,
    iterated_frame_connection_component g D hg ht c hc hp σ ρ ν μ]
  unfold riemann4
  rw [Finset.sum_sub_distrib]
  ring

/-- The ordinary trace of u ↦ R(u,Eν)Eμ is the original `ricci4 μ ν`, with
the contracted slots σ,μ,σ,ν in precisely that order. -/
private theorem ricciTrace_eq_ricci4 (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source) (μ ν : Fin 4)
    (hreg : MDifferentiableAt I₄ ((𝓘(ℝ,Vec4)).prod 𝓘(ℝ,Vec4 →L[ℝ] Vec4)) (fun q =>
      TotalSpace.mk' (Vec4 →L[ℝ] Vec4) q (D (AtlasChart.field c (basisVec4 μ)) q)) p) :
    ricciTrace D p (AtlasChart.field c (basisVec4 μ)) (AtlasChart.field c (basisVec4 ν)) hreg =
        ricci4 (metricInChart4 g c) (c p) μ ν := by
  classical
  let s := fun i : Fin 4 => AtlasChart.field c (basisVec4 i)
  let R := firstEndomorphism D p (s ν) (s μ) hreg
  obtain ⟨b,hb,rep⟩ := exists_chartBasis4 c hc hp
  change LinearMap.trace ℝ (TangentSpace I₄ p) R.toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  change (∑ i : Fin 4, LinearMap.toMatrix b b R.toLinearMap i i) = ∑ i : Fin 4, riemann4 (metricInChart4 g c) (c p) i μ i ν
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply]
  change (b.repr (R (b i))) i = _
  rw [hb i]
  have val : R (s i p) = curvature D (s i) (s ν) (s μ) p :=
    firstEndomorphism_apply D p _ _ _ hreg (AtlasChart.field_mdifferentiable c hc (basisVec4 i) hp)
  change (b.repr (R (s i p))) i = _
  rw [val]
  have co := rep (curvature D (s i) (s ν) (s μ) p) i
  rw [Module.Basis.equivFun_apply] at co
  exact co.trans (curvature_operator_eq_riemann4 g D hg ht c hc hp i μ i ν)

theorem curvatureTensor4_chart (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (σ ρ μ ν : Fin 4) :
    (mvfderiv I₄ c p (curvatureTensor D (leviCivita_contMDiffOn g D hg ht) ht p (AtlasChart.field c (basisVec4 μ) p)
      (AtlasChart.field c (basisVec4 ν) p) (AtlasChart.field c (basisVec4 ρ) p))) σ =
      riemann4 (metricInChart4 g c) (c p) σ ρ μ ν := by
  have h (i : Fin 4) : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (AtlasChart.field c (basisVec4 i) q)) c.source :=
    fun _ hq => (AtlasChart.field_smooth c hc _ hq).contMDiffWithinAt
  rw [curvatureTensor_apply D (leviCivita_contMDiffOn g D hg ht) ht c.open_source hp _ _ _ (h μ) (h ν) (h ρ)]
  exact curvature_operator_eq_riemann4 g D hg ht c hc hp σ ρ μ ν

theorem ricciTensor4_chart (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (μ ν : Fin 4) :
    ricciTensor D (leviCivita_contMDiffOn g D hg ht) ht p (AtlasChart.field c (basisVec4 μ) p) (AtlasChart.field c (basisVec4 ν) p) =
      ricci4 (metricInChart4 g c) (c p) μ ν := by
  have h (i : Fin 4) : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (AtlasChart.field c (basisVec4 i) q)) c.source :=
    fun _ hq => (AtlasChart.field_smooth c hc _ hq).contMDiffWithinAt
  exact (ricciTensor_on_fields D (leviCivita_contMDiffOn g D hg ht) ht c.open_source hp _ _ (h μ) (h ν)).trans
    (ricciTrace_eq_ricci4 g D hg ht c hc hp μ ν
      (covAction_mdifferentiable D c.open_source (leviCivita_contMDiffOn g D hg ht _ c.open_source) hp _ (h μ)))

/-- On every smooth four-manifold, every smooth pseudo-Riemannian metric has
a smooth Levi–Civita connection whose intrinsic multilinear Riemann tensor
and basis-free Ricci tensor are exactly the original component expressions in
every chart of the maximal smooth atlas. -/
theorem exists_intrinsicCurvature_inCharts4 (g : PseudoRiemannianMetric I₄ M) :
    ∃ D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
      ∃ hg : g.Compatible D, ∃ ht : D.torsion = 0, D.ContMDiffCovariantDerivative ∞ ∧
      ∀ (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
        (p : M) (_hp : p ∈ c.source),
      (∀ σ ρ μ ν : Fin 4,
        (mvfderiv I₄ c p (curvatureTensor D (leviCivita_contMDiffOn g D hg ht) ht p (AtlasChart.field c (basisVec4 μ) p)
          (AtlasChart.field c (basisVec4 ν) p) (AtlasChart.field c (basisVec4 ρ) p))) σ =
          riemann4 (metricInChart4 g c) (c p) σ ρ μ ν) ∧
      (∀ μ ν : Fin 4, ricciTensor D (leviCivita_contMDiffOn g D hg ht) ht p (AtlasChart.field c (basisVec4 μ) p) (AtlasChart.field c (basisVec4 ν) p) =
          ricci4 (metricInChart4 g c) (c p) μ ν) := by
  obtain ⟨D, hs, hg, ht, _⟩ := intrinsicChartLeviCivita4_holds (M := M) g
  exact ⟨D, hg, ht, hs, fun c hc p hp => ⟨curvatureTensor4_chart g D hg ht c hc hp, ricciTensor4_chart g D hg ht c hc hp⟩⟩

end TruthMines.BlackHoleUniqueness.ManifoldCurvature
