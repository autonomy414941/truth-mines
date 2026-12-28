module

public import TruthMines.Results.ErgoregionNullLifetime.Rates

/-! The first prolongation tested against a field with prescribed value
gives the intrinsic Jacobi equation for the Killing field along a geodesic. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.StationaryNullConfinement

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}

open Jacobi
variable (met : g.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : g.IsIntrinsicKillingOn T univ)
  {γ : ℝ → M} {t : ℝ} {J : Set ℝ}

def action (D : Conn) (T : Field) (z : TM) : TM :=
  TotalSpace.mk' E z.1 (D T z.1 z.2)

include hs hT in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem action_smooth : ContMDiff ((I₀).tangent) ((I₀).tangent) ∞ (action D T) := by
  have h := (hs univ isOpen_univ).contMDiff (σ := T) hT.contMDiffOn
  have fst : ContMDiff ((I₀).tangent) I₀ ∞ (fun z : TM => z.1) := contMDiff_proj (TangentSpace I₀ : M → Type _)
  have a := (contMDiffOn_univ.mp h).comp fst
  exact a.clm_bundle_apply (contMDiff_id (I := (I₀).tangent) (M := TM))

local notation "velγ" => curveVelocity (I := I₀) γ
local notation "A" => (fun s => D T (γ s) (velγ s))

include hs hT in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem smooth_killing_rate (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t) :
    SmoothAt γ A t :=
  (action_smooth (hs := hs) hT _).comp t (velocity_smooth hg)

include met ht hT hk in
omit [T2Space M] in
theorem second_test (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {U : Set M} (op : IsOpen U) (hp : p ∈ U) {W : Field}
    (hW : ContMDiffOn I₀ (I₀).tangent ∞ (fun q => TotalSpace.mk' E q (W q)) U)
    (v : TangentSpace I₀ p) :
    D (along D W T) p v =
      curvatureTensor D hs ht p v (T p) (W p) + D T p (D W p v) := by
  obtain ⟨s,hv,sm⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E v
  have ks : g.IsIntrinsicKillingOn T (U ∩ interior s) :=
    ⟨fun q _ => hk.1 q (mem_univ _), fun q _ => hk.2 q (mem_univ _)⟩
  have h := KillingTransport.killing_second_covariant_derivative g D hs met ht T (extend E v) W
    (op.inter isOpen_interior) (show p ∈ U ∩ interior s from
      ⟨hp,mem_interior_iff_mem_nhds.mpr hv⟩) hT.contMDiffOn ks
    (sm.mono (inter_subset_right.trans interior_subset)) (hW.mono inter_subset_left)
  simp only [KillingTransport.secondCovariant,extend_apply_self] at h
  exact sub_eq_iff_eq_add.mp h

include met ht hT hk in
omit [T2Space M] in
private theorem acceleration_pair
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (geo : IsGeodesicOn D γ J) (op : IsOpen J) (dt : t ∈ J)
    {U : Set M} (o : IsOpen U) (hp : γ t ∈ U) {W : Field}
    (hW : ContMDiffOn I₀ (I₀).tangent ∞ (fun q => TotalSpace.mk' E q (W q)) U) :
    g.form (γ t) (alongRate D γ A t) (W (γ t)) =
      g.form (γ t) (curvatureTensor D hs ht (γ t) (velγ t) (T (γ t)) (velγ t)) (W (γ t)) := by
  have hg := geo.1.contMDiffAt (op.mem_nhds dt)
  have sw := hW.contMDiffAt (o.mem_nhds hp)
  have sy : ContMDiffAt I₀ (I₀).tangent ∞ (fun q => TotalSpace.mk' E q (along D W T q)) (γ t) :=
    (((hs U o).contMDiff (σ := T) hT.contMDiffOn).clm_bundle_apply hW).contMDiffAt
      (o.mem_nhds hp)
  have rate₁ := metric_along_deriv g D met hg (smooth_killing_rate (hs := hs) hT hg)
    (W := fun s => W (γ s)) (sw.comp t hg)
  have rate₂ := metric_along_deriv g D met hg (V := fun s => along D W T (γ s)) (sy.comp t hg)
    (velocity_smooth hg)
  rw [section_rate D W hg sw] at rate₁
  rw [section_rate D _ hg sy,alongRate_geodesic_velocity_zero D geo op dt,map_zero,add_zero,
    second_test met ht hT hk hs o hp hW,map_add,add_apply] at rate₂
  have h := ((rate₁.add rate₂).congr_of_eventuallyEq
    (show (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 t] _ from
      Eventually.of_forall fun s => (skew met ht hk (velγ s) (W (γ s))).symm)).unique
        (hasDerivAt_const t (0 : ℝ))
  linarith only [h, skew met ht hk (velγ t) (D W (γ t) (velγ t)),
    curvatureTensor_metric_skew g D met hs ht (γ t) (velγ t) (T (γ t)) (W (γ t)) (velγ t)]

include met ht hT hk in
omit [T2Space M] in
theorem killing_rate
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (geo : IsGeodesicOn D γ J) (op : IsOpen J) (dt : t ∈ J) :
    alongRate D γ A t = -curvatureTensor D hs ht (γ t) (T (γ t)) (velγ t) (velγ t) := by
  have sk : curvatureTensor D hs ht (γ t) (velγ t) (T (γ t)) (velγ t) =
      -curvatureTensor D hs ht (γ t) (T (γ t)) (velγ t) (velγ t) :=
    curvature_skew D (extend E (velγ t)) (extend E (T (γ t))) (extend E (velγ t)) (γ t)
  rw [← sk]
  apply g.eq_of_form_eq
  intro v
  obtain ⟨s,hv,sm⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E v
  simpa only [extend_apply_self] using acceleration_pair met ht hT hk hs geo op dt
    isOpen_interior (mem_interior_iff_mem_nhds.mpr hv) (sm.mono interior_subset)

end TruthMines.Results.StationaryNullConfinement
