module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.PlaneNormalChart
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.IndexTrace
import Mathlib.Tactic

/-! # The actual Levi-Civita geodesic equation on the area chart

The Christoffel acceleration of the native connection is recovered
from the intrinsic Koszul identity on the ordinary affine model chart.
Thus the curve equations used by the index form are precisely those
of the actual normal-chart geodesics. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "I₂" => 𝓘(ℝ,Plane)
local notation "chart" => OpenPartialHomeomorph.refl Plane
local notation "Conn" => CovariantDerivative I₂ Plane (TangentSpace I₂ : Plane→Type)

private theorem model_chart_maximal : chart∈IsManifold.maximalAtlas I₂ ∞ Plane := by
  simpa only [chartAt_self_eq] using IsManifold.chart_mem_maximalAtlas (I:=I₂) (n:=∞) (0:Plane)

private theorem model_field (v:Plane) (q:Plane):AtlasChart.field chart v q=v := by
  unfold AtlasChart.field
  change ((mfderiv I₂ I₂ (id:Plane→Plane) q).inverse) v=v
  rw [mfderiv_id,ContinuousLinearMap.inverse_id]
  rfl

private theorem metric_chart_eq {μ:ℝ} (hm:μ≠0) (a:Plane→ℝ) (ha:ContDiff ℝ ∞ a):
    AtlasChart.metricInChart (conformalRiemannianMetric hm a ha) chart=conformalAreaPair μ a := by
  funext q
  unfold AtlasChart.metricInChart
  change (conformalAreaPair μ a q).bilinearComp ((mfderiv I₂ I₂ (id:Plane→Plane) q).inverse)
    ((mfderiv I₂ I₂ (id:Plane→Plane) q).inverse)=conformalAreaPair μ a q
  rw [mfderiv_id,ContinuousLinearMap.inverse_id]
  apply ContinuousLinearMap.ext;intro v
  apply ContinuousLinearMap.ext;intro w
  rfl

private theorem pair_rate (μ:ℝ) {a:Plane→ℝ} {q:Plane} (ha:DifferentiableAt ℝ a q) (u v w:Plane):
    fderiv ℝ (conformalAreaPair μ a) q u v w=
      2*directional u a q*conformalAreaPair μ a q v w := by
  let _ : IsBoundedSMul ℝ (Plane→L[ℝ] ℝ):=IsBoundedSMul.of_norm_smul_le fun c f=>ContinuousLinearMap.opNorm_smul_le c f
  let _ : IsBoundedSMul ℝ (Plane→L[ℝ] Plane→L[ℝ] ℝ):=IsBoundedSMul.of_norm_smul_le fun c f=>ContinuousLinearMap.opNorm_smul_le c f
  have E:HasFDerivAt (fun x=>Real.exp (2*a x))
      ((2*Real.exp (2*a q))•fderiv ℝ a q) q := by
    have d:=((ha.hasFDerivAt.const_mul (2:ℝ))).exp
    convert d using 1
    apply ContinuousLinearMap.ext;intro v
    simp only [smul_apply,smul_eq_mul]
    ring
  have H:=E.smul_const (flatAreaPair μ)
  change HasFDerivAt (conformalAreaPair μ a) _ q at H
  rw [H.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,directional,conformalAreaPair]
  ring

/-- In the affine chart the native Levi-Civita connection applied to
constant equal vector fields has the exact conformal Christoffel action. -/
theorem native_conformal_connection_diagonal {μ:ℝ} (hm:μ≠0) (a:Plane→ℝ) (ha:ContDiff ℝ ∞ a)
    (D:Conn) (hmet:(conformalRiemannianMetric hm a ha).Compatible D) (htor:D.torsion=0)
    (q v:Plane) :
    (D (fun _=>v) q v:Plane)=
      (2*directional v a q)•v-
        (μ^2*v.1^2+v.2^2)•(μ⁻¹^2*orbitD 0 a q,orbitD 1 a q) := by
  let G:=conformalRiemannianMetric hm a ha
  let B:=conformalAreaPair μ a q
  let W:Plane:=D (fun _=>v) q v
  have ht:q∈(chart).target:=by simp
  have hs:q∈(chart).source:=by simp
  have K(w:Plane):B W w=2*directional v a q*B v w-directional w a q*B v v := by
    have H:=AtlasChart.koszul chart model_chart_maximal G D hmet htor hs v v w
    have A(u v w:Plane):G.metricRate (AtlasChart.field chart u) (AtlasChart.field chart v) (AtlasChart.field chart w) q=
        2*directional u a q*B v w := by
      have T:=AtlasChart.metricRate_chart G chart model_chart_maximal ht u v w
      change G.metricRate (AtlasChart.field chart u) (AtlasChart.field chart v) (AtlasChart.field chart w) q=_ at T
      rw [metric_chart_eq hm a ha] at T
      exact T.trans (pair_rate μ (ha.differentiable (by simp) q) u v w)
    rw [A,A,A] at H
    have field(v:Plane):AtlasChart.field chart v=(fun _=>v) := funext (model_field v)
    simp only [field] at H
    change 2*B W w=_ at H
    have sym:B w v=B v w:=by simp only [B,pair_eval];ring
    rw [sym] at H
    linarith only [H]
  have K0:=K (planarBasis 0)
  have K1:=K (planarBasis 1)
  have e:Real.exp (2*a q)≠0:=(Real.exp_pos _).ne'
  change W=_
  apply Prod.ext
  · simp only [B,pair_eval,show (planarBasis 0).1=1 from rfl,show (planarBasis 0).2=0 from rfl,
      one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add,show directional (planarBasis 0) a q=orbitD 0 a q from rfl] at K0
    simp only [Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
    field_simp [hm,e] at K0 ⊢
    linear_combination K0
  · simp only [B,pair_eval,show (planarBasis 1).1=0 from rfl,show (planarBasis 1).2=1 from rfl,
      one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add,show directional (planarBasis 1) a q=orbitD 1 a q from rfl] at K1
    simp only [Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
    field_simp [e] at K1
    linear_combination K1

private theorem model_vderiv (q:Plane) (v:Plane):
    mvfderiv I₂ (id:Plane→Plane) q v=v := by
  rw [mvfderiv_eq_fderiv,fderiv_id]
  rfl

private theorem chart_velocity_model (γ:ℝ→Plane) :
    chartVelocity chart γ=deriv γ := by
  funext t
  unfold chartVelocity curveVelocity
  change mvfderiv I₂ (id:Plane→Plane) (γ t) (mfderiv 𝓘(ℝ,ℝ) I₂ γ t (1:ℝ))=deriv γ t
  rw [model_vderiv,mfderiv_eq_fderiv]
  rw [deriv]
  rfl

/-- The ordinary geodesic equation follows directly from the actual
intrinsic definition, including the same connection choice. -/
theorem native_conformal_geodesic_acceleration {μ:ℝ} (hm:μ≠0) (a:Plane→ℝ) (ha:ContDiff ℝ ∞ a)
    (D:Conn) (hmet:(conformalRiemannianMetric hm a ha).Compatible D) (htor:D.torsion=0)
    {γ:ℝ→Plane} {J:Set ℝ} (geo:IsGeodesicOn D γ J) {t:ℝ}(ht:t∈J) :
    let q:=γ t
    let v:=deriv γ t
    HasDerivAt (deriv γ)
      (-(2*directional v a q)•v+(μ^2*v.1^2+v.2^2)•(μ⁻¹^2*orbitD 0 a q,orbitD 1 a q)) t := by
  dsimp only
  have E:=geo.2 chart model_chart_maximal t ht (by simp)
  rw [chart_velocity_model] at E
  have field(v:Plane):AtlasChart.field chart v=(fun _=>v) := funext (model_field v)
  rw [field] at E
  change HasDerivAt (deriv γ)
    (-mvfderiv I₂ (id:Plane→Plane) (γ t) (D (fun _=>deriv γ t) (γ t) (deriv γ t))) t at E
  rw [model_vderiv] at E
  have A:=native_conformal_connection_diagonal hm a ha D hmet htor (γ t) (deriv γ t)
  have G:-(D (fun _=>deriv γ t) (γ t) (deriv γ t):Plane)=
      -(2*directional (deriv γ t) a (γ t))•deriv γ t+
        (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•(μ⁻¹^2*orbitD 0 a (γ t),orbitD 1 a (γ t)) := by
    rw [A,neg_sub]
    module
  convert E using 1
  exact G.symm

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
