module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisDistanceAsymptotic
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.DistanceRealizingArcs
import Mathlib.Tactic

/-! # Compact maximal locus of minimizing meridians

Rather than assuming optical cut-locus regularity at infinite
optical time, the area comparison can use the compact set of all
points lying on a distance-realizing axis-to-axis arc. The local
normal flow of a genuine minimizing meridian contradicts maximality
of a transverse test function if it increases that function without
increasing length. -/
@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal Topology Interval ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def minimalLocus (μ:ℝ) (F:Fields) (D:Set Plane) (a b:Plane):Set D :=
  {p|finiteAreaDistance μ F D a p.val+finiteAreaDistance μ F D b p.val=finiteAreaDistance μ F D a b}

theorem minimalLocus_compact {μ:ℝ} {F:Fields} {D:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    {a b:Plane}(ha:a∈D)(hb:b∈D) :
    IsCompact (minimalLocus μ F D a b) := by
  letI:CompactSpace D:=isCompact_iff_compactSpace.mp hK
  have ac:Continuous (fun p:D=>finiteAreaDistance μ F D a p.val):=
    (continuous_finiteAreaDistance hD hK hF ha).comp_continuous continuous_subtype_val (fun p=>p.property)
  have bc:Continuous (fun p:D=>finiteAreaDistance μ F D b p.val):=
    (continuous_finiteAreaDistance hD hK hF hb).comp_continuous continuous_subtype_val (fun p=>p.property)
  exact (isClosed_eq (ac.add bc) continuous_const).isCompact

/-- Every point of a genuine smooth length-minimizing bridge,
including a varied bridge of no greater length, belongs to the
entire global minimal locus, even when its endpoints are merely
representatives of the two collapsed axes. -/
theorem arc_in_minimalLocus {μ:ℝ} {F:Fields} {D:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    {a b:Plane}(ha:a∈D)(hb:b∈D) {γ:ℝ→Plane}
    (img:MapsTo γ (Icc 0 1) D) (reg:∀s∈Icc 0 1,ContDiffAt ℝ 1 γ s)
    (a0:finiteAreaDistance μ F D a (γ 0)=0)
    (b0:finiteAreaDistance μ F D b (γ 1)=0)
    (length:∫s in (0:ℝ)..1,areaSpeed μ F (γ s) (deriv γ s)≤finiteAreaDistance μ F D a b) :
    ∀s,∀hs:s∈Icc 0 1,⟨γ s,img hs⟩∈minimalLocus μ F D a b := by
  intro s hs
  let f:=fun t=>areaSpeed μ F (γ t) (deriv γ t)
  have C:=speed_continuous μ F hF reg img
  have I:=C.intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  have comp(u v:ℝ)(u0:0≤u)(v1:v≤1)(uv:u≤v) :
      finiteAreaDistance μ F D (γ u) (γ v)≤∫t in u..v,f t := by
    have win(t:ℝ)(ht:t∈Icc 0 1):(v-u)*t+u∈Icc (0:ℝ) 1:=by
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr uv) ht.1) u0
      · have H:=mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr uv)
        linarith only [H,v1]
    have arcReg(t:ℝ)(ht:t∈Icc 0 1):ContDiffAt ℝ 1 (arcSection γ u v) t :=
      (reg _ (win t ht)).comp t ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
    have arcImg:MapsTo (arcSection γ u v) (Icc 0 1) D:=fun t ht=>img (win t ht)
    have Z:=areaDistance_le (HasAreaChain.arc (μ:=μ) (F:=F) (arcSection γ u v) arcReg arcImg)
    rw [section_length μ F hF reg img u0 v1 uv] at Z
    have e0:arcSection γ u v 0=γ u:=by simp [arcSection]
    have e1:arcSection γ u v 1=γ v:=by simp [arcSection]
    rw [e0,e1] at Z
    have W:=ENNReal.toReal_mono ENNReal.ofReal_ne_top Z
    rwa [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg uv (fun _ _=>areaSpeed_nonneg μ F _ _))] at W
  have L:=comp 0 s le_rfl hs.2 hs.1
  have R:=comp s 1 hs.1 le_rfl hs.2
  have sym(p q:Plane):finiteAreaDistance μ F D p q=finiteAreaDistance μ F D q p:=by
    unfold finiteAreaDistance
    rw [areaDistance_symm μ F D p q]
  have S:=finiteAreaDistance_triangle (μ:=μ) hD hK hF ha (img (left_mem_Icc.2 zero_le_one)) (img hs)
  have T:=finiteAreaDistance_triangle (μ:=μ) hD hK hF hb (img (right_mem_Icc.2 zero_le_one)) (img hs)
  rw [a0,zero_add] at S
  rw [b0,zero_add,sym (γ 1) (γ s)] at T
  have H:=finiteAreaDistance_triangle (μ:=μ) hD hK hF ha (img hs) hb
  rw [sym (γ s) b] at H
  have hs':s∈uIcc (0:ℝ) 1:=by simpa only [uIcc_of_le zero_le_one] using hs
  have add:=intervalIntegral.integral_add_adjacent_intervals (I.mono_set (uIcc_subset_uIcc_left hs'))
    (I.mono_set (uIcc_subset_uIcc_right hs'))
  change finiteAreaDistance μ F D a (γ s)+finiteAreaDistance μ F D b (γ s)=finiteAreaDistance μ F D a b
  linarith only [H,S,T,L,R,add,length]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
