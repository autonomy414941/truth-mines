module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NormalAreaDistanceLower
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NormalAreaDistanceUpper
import Mathlib.Tactic

/-! # The exact local intrinsic distance in genuine normal coordinates

The upper comparison uses a realized radial geodesic of the true
positive conformal metric. The lower comparison is valid even for
competitors which travel through a collapsed axis, because the smooth
clipped radial potential is defined on the entire closed orbit domain. -/
@[expose] public noncomputable section
open Filter Set Metric
open scoped Topology ENNReal ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

namespace ConformalNormalChart
variable {μ : ℝ} {a : Plane→ℝ} {p : Plane} {hm : μ≠0} {ha : ContDiff ℝ ∞ a}
variable (N : ConformalNormalChart hm a ha p)

theorem exact_radial_distance (hμ : 0<μ) {F : Fields} {D O : Set Plane}
    (hD : Convex ℝ D) (hK : IsCompact D) (hF : ContinuousOn (completionDensity F) D)
    (hO : IsOpen O) (hpO : p∈O) (OD : O⊆D)
    (positive : ∀z∈O, 0<F.axial z) (same : EqOn a F.k O) :
    ∃ R:ℝ, 0<R ∧ ∀ v∈N.exp.source, radialNorm μ a p v≤R →
      (∀ t∈Icc (0:ℝ) 1,N.exp (t•v)∈O) ∧
      finiteAreaDistance μ F D p (N.exp v)=radialNorm μ a p v := by
  obtain ⟨R,hR,h⟩:=N.radial_lower_distance hμ hD hK hF hO hpO OD positive same
  refine ⟨R,hR,fun v hv hvR=>?_⟩
  obtain ⟨path,lower⟩:=h v hv hvR
  have upper:=N.radial_upper_distance hF hv (fun t ht=>OD (path t ht))
    (fun t ht=>positive _ (path t ht)) (fun t ht=>same (path t ht))
  change _≤ENNReal.ofReal (radialNorm μ a p v) at upper
  have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
  rw [ENNReal.toReal_ofReal (show 0≤radialNorm μ a p v from Real.sqrt_nonneg _)] at hh
  exact ⟨path,le_antisymm hh lower⟩

/-- In a neighborhood of each regular point there is an exact normal
coordinate distance formula, with the neighborhood including short
radial geodesics of the unextended positive conformal factor. -/
theorem exact_normal_distance_near (hμ : 0<μ) {F : Fields} {D O : Set Plane}
    (hD : Convex ℝ D) (hK : IsCompact D) (hF : ContinuousOn (completionDensity F) D)
    (hO : IsOpen O) (hpO : p∈O) (OD : O⊆D)
    (positive : ∀z∈O, 0<F.axial z) (same : EqOn a F.k O) :
    ∀ᶠ q in 𝓝 p, q∈O ∧ q∈N.exp.target ∧
      (∀ t∈Icc (0:ℝ) 1,N.exp (t•N.exp.symm q)∈O) ∧
      finiteAreaDistance μ F D p q=radialNorm μ a p (N.exp.symm q) := by
  obtain ⟨R,hR,h⟩:=N.exact_radial_distance hμ hD hK hF hO hpO OD positive same
  have zS:(0:Plane)∈N.exp.source := by rw [N.source];exact mem_ball_self N.positive
  have pT:p∈N.exp.target := Eq.mp (congrArg (fun x=>x∈N.exp.target) N.base) (N.exp.map_source zS)
  have log0:N.exp.symm p=0 := (congrArg N.exp.symm N.base.symm).trans (N.exp.left_inv zS)
  have cf:ContinuousAt (fun q=>radialNorm μ a p (N.exp.symm q)) p := by
    have hlog:ContinuousAt N.exp.symm p:=N.exp.continuousAt_symm pT
    exact (((conformalAreaPair μ a p).continuous.continuousAt.comp hlog).clm_apply hlog).sqrt
  have h0:radialNorm μ a p (N.exp.symm p)=0 := by
    rw [log0];simp [radialNorm]
  have near:∀ᶠ q in 𝓝 p, radialNorm μ a p (N.exp.symm q)<R :=
    cf.tendsto.eventually (eventually_lt_nhds (by rw [h0];exact hR))
  filter_upwards [hO.mem_nhds hpO,N.exp.open_target.mem_nhds pT,near] with q qO qT qR
  obtain ⟨path,hq⟩:=h (N.exp.symm q) (N.exp.map_target qT) qR.le
  exact ⟨qO,qT,path,by simpa only [N.exp.right_inv qT] using hq⟩


/-- The same sharp lower comparison works relative to a closed domain.
If its genuine local radial arc stays in the domain, it realizes the
actual intrinsic distance, even when the center is a regular boundary
point. The radial arc containment is established from reflection
symmetry in the next geometric step. -/
theorem exact_radial_distance_relative (hμ : 0<μ) {F : Fields} {D O : Set Plane}
    (hD : Convex ℝ D) (hK : IsCompact D) (hF : ContinuousOn (completionDensity F) D)
    (hO : IsOpen O) (hpO : p∈O) (hpD : p∈D)
    (positive : ∀z∈O∩D, 0<F.axial z) (same : EqOn a F.k (O∩D)) :
    ∃R:ℝ,0<R ∧ ∀v∈N.exp.source, radialNorm μ a p v≤R →
      (∀t∈Icc (0:ℝ) 1,N.exp (t•v)∈O) ∧
      ((∀t∈Icc (0:ℝ) 1,N.exp (t•v)∈D) →
        finiteAreaDistance μ F D p (N.exp v)=radialNorm μ a p v) := by
  obtain ⟨R,hR,h⟩:=N.radial_lower_distance_relative hμ hD hK hF hO hpO hpD positive same
  refine ⟨R,hR,fun v hv vr=>?_⟩
  obtain ⟨path,lower⟩:=h v hv vr
  refine ⟨path,fun inside=>?_⟩
  have qD:N.exp v∈D:=by simpa only [one_smul] using inside 1 (right_mem_Icc.2 zero_le_one)
  have upper:=N.radial_upper_distance hF hv inside
    (fun t ht=>positive _ ⟨path t ht,inside t ht⟩)
    (fun t ht=>same ⟨path t ht,inside t ht⟩)
  change _≤ENNReal.ofReal (radialNorm μ a p v) at upper
  have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
  rw [ENNReal.toReal_ofReal (show 0≤radialNorm μ a p v from Real.sqrt_nonneg _)] at hh
  exact le_antisymm hh (lower qD)

end ConformalNormalChart

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
