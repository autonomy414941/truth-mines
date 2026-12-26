module

public import TruthMines.Results.ErgoregionNullLifetime.Statement
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate

/-! Restricting the ambient Killing equation and its first prolongation to geodesics. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {ht : D.torsion = 0} {Λ m : ℝ}

open Jacobi
variable {γ : ℝ → M} {t : ℝ} {J : Set ℝ}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem acceleration_smooth
    (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
    (hT : CMDiff ∞ (T% T)) : CMDiff ∞ (T% (along D T T)) := by
  have h := ((hs univ isOpen_univ).contMDiff (σ := T) hT.contMDiffOn).clm_bundle_apply
    hT.contMDiffOn
  exact fun p => h.contMDiffAt (univ_mem (α := M))

omit [T2Space M] in
theorem skew (met : g.Compatible D) (ht : D.torsion = 0)
    (hk : g.IsIntrinsicKillingOn T univ) (v w : TangentSpace I₀ p) :
    g.form p (D T p v) w + g.form p (D T p w) v = 0 := by
  have h := (g.isIntrinsicKillingOn_iff_deformation D met ht T univ hk.1).mp hk
  have eq := DFunLike.congr_fun (DFunLike.congr_fun (h p (mem_univ _)) v) w
  simpa [PseudoRiemannianMetric.deformation] using eq

omit [T2Space M] in
theorem acceleration_curvature (met : g.Compatible D)
    (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
    (ht : D.torsion = 0) (hT : CMDiff ∞ (T% T)) (hk : g.IsIntrinsicKillingOn T univ)
    (v : TangentSpace I₀ p) :
    curvatureTensor D hs ht p v (T p) (T p) =
      D (along D T T) p v - D T p (D T p v) := by
  obtain ⟨s,hp,sm⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E v
  have ks : g.IsIntrinsicKillingOn T (interior s) :=
    ⟨fun q _ => hk.1 q (mem_univ _), fun q _ => hk.2 q (mem_univ _)⟩
  have h := KillingTransport.killing_second_covariant_derivative g D hs met ht T (extend E v) T
    isOpen_interior (mem_interior_iff_mem_nhds.mpr hp)
    hT.contMDiffOn ks (sm.mono interior_subset) hT.contMDiffOn
  simpa only [KillingTransport.secondCovariant,extend_apply_self] using h.symm

omit [T2Space M] in
theorem section_rate (D : Conn) (Y : Field)
    (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t) (hY : CMDiffAt ∞ (T% Y) (γ t)) :
    alongRate D γ (fun s => Y (γ s)) t = D Y (γ t) (curveVelocity (I := I₀) γ t) := by
  let c := chartAt E (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : γ t ∈ c.source := mem_chart_source E _
  have sm : SmoothAt γ (fun s => Y (γ s)) t := hY.comp t hg
  have d := chart_curve_hasDerivAt (AtlasConnection.coordinateVelocity_smooth c hc hp Y hY) hg
  apply (AtlasChart.deriv_invertible c hc hp).injective
  change chartField c γ (alongRate D γ (fun s => Y (γ s))) t =
    mvfderiv I₀ c (γ t) (D Y (γ t) (curveVelocity (I := I₀) γ t))
  rw [alongRate_chart D c hc hp hg sm, AtlasChart.projected_covariant_action_vec
    (Module.finBasis ℝ E) c hc D hp Y (hY.mdifferentiableAt (by simp))]
  exact congrArg (· + AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
    (chartField c γ (fun s => Y (γ s)) t) (chartVelocity c γ t)) d.deriv

omit [T2Space M] in
theorem pairing_rate (met : g.Compatible D) (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (hT : CMDiffAt ∞ (T% T) (γ t)) (hN : CMDiffAt ∞ (T% N) (γ t)) :
    HasDerivAt (fun s => g.form (γ s) (T (γ s)) (N (γ s)))
      (g.form (γ t) (D T (γ t) (curveVelocity (I := I₀) γ t)) (N (γ t)) +
       g.form (γ t) (T (γ t)) (D N (γ t) (curveVelocity (I := I₀) γ t))) t := by
  rw [← section_rate D T hg hT,← section_rate D N hg hN]
  exact metric_along_deriv g D met hg (hT.comp t hg) (hN.comp t hg)

omit [T2Space M] in
theorem norm_rate (met : g.Compatible D) (ht : D.torsion = 0)
    (hT : CMDiff ∞ (T% T)) (hk : g.IsIntrinsicKillingOn T univ)
    (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t) :
    HasDerivAt (fun s => g.form (γ s) (T (γ s)) (T (γ s)))
      (-2 * g.form (γ t) (along D T T (γ t)) (curveVelocity (I := I₀) γ t)) t := by
  have h := pairing_rate met hg (hT _) (hT _)
  rw [g.symmetric (γ t) (T (γ t))] at h
  convert h using 1
  change -2 * g.form (γ t) (D T (γ t) (T (γ t))) _ = _
  linarith only [skew met ht hk (T (γ t)) (curveVelocity (I := I₀) γ t)]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem velocity_smooth (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t) :
    SmoothAt γ (curveVelocity (I := I₀) γ) t := by
  have h := tangentLift_smoothAt hg
  rw [modelWithCornersSelf_prod] at h
  exact h

omit [T2Space M] in
theorem velocity_rate (met : g.Compatible D) (geo : IsGeodesicOn D γ J)
    (oJ : IsOpen J) (ht : t ∈ J) (Y : Field) (hY : CMDiff ∞ (T% Y)) :
    HasDerivAt (fun s => g.form (γ s) (Y (γ s)) (curveVelocity (I := I₀) γ s))
      (g.form (γ t) (D Y (γ t) (curveVelocity (I := I₀) γ t))
        (curveVelocity (I := I₀) γ t)) t := by
  have hg := geo.1.contMDiffAt (oJ.mem_nhds ht)
  have d := metric_along_deriv g D met hg (V := fun s => Y (γ s)) ((hY _).comp t hg)
    (velocity_smooth hg)
  rw [section_rate D Y hg (hY _),alongRate_geodesic_velocity_zero D geo oJ ht,
    map_zero,add_zero] at d
  exact d

end TruthMines.Results.ErgoregionNullLifetime
