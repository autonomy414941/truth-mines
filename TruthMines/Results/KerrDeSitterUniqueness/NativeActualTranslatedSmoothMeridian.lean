/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderPolarFold
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderLimitFamily
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripSmoothMeridian
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripLipschitz
import Mathlib.Tactic

/-! The prescribed actual isometric curve of a represented cylinder
has a regular smooth meridian, using only its true elapsed-time
and density bounds. Attainment of the minimum is a separate input. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Real-time parametrization of an actual unit-interval curve. Only
its open elapsed interval is used for the intrinsic geodesic. -/
def areaElapsedParameter (D t:ℝ):AreaUnitInterval:=
  ⟨min (max 0 (t/D)) 1,⟨le_min (le_max_left _ _) zero_le_one,min_le_right _ _⟩⟩

theorem areaElapsedParameter_val {D t:ℝ}(hD:0<D)(ht:t∈Ioo 0 D):
    (areaElapsedParameter D t).val=t/D:=by
  have h0:0≤t/D:=div_nonneg ht.1.le hD.le
  have h1:t/D≤1:=(div_le_iff₀ hD).mpr (by simpa using ht.2.le)
  simp [areaElapsedParameter,max_eq_right h0,min_eq_left h1]

def areaElapsedCurve (γ:AreaUnitInterval→OrbitPlane)(D:ℝ)(t:ℝ):OrbitPlane:=
  γ (areaElapsedParameter D t)

theorem areaElapsedCurve_actual {D c C:ℝ}(hD:0<D)(F:AreaMetric.Fields)(γ:AreaUnitInterval→OrbitPlane)
    (htime:∀s:AreaUnitInterval,0<s.val→s.val<1→
      0<(γ s).2∧(γ s).2<Real.pi∧
      c*(1-Real.cos (γ s).2)≤D*s.val∧D*s.val≤C*(1-Real.cos (γ s).2)∧
      c*(1+Real.cos (γ s).2)≤D-D*s.val∧D-D*s.val≤C*(1+Real.cos (γ s).2)∧
      finiteAreaDistance 1 F infiniteAreaStrip (0,0) (γ s)=D*s.val∧
      finiteAreaDistance 1 F infiniteAreaStrip (γ s) (0,Real.pi)=D*(1-s.val))
    (hisom:∀s t:AreaUnitInterval,0<s.val→s.val<1→0<t.val→t.val<1→
      finiteAreaDistance 1 F infiniteAreaStrip (γ s) (γ t)=D*|s.val-t.val|):
    let γreal:=areaElapsedCurve γ D
    MapsTo γreal (Ioo 0 D) ((univ:Set ℝ)×ˢIoo 0 Real.pi)∧
      (∀s∈Ioo 0 D,∀t∈Ioo 0 D,
        finiteAreaDistance 1 F infiniteAreaStrip (γreal s) (γreal t)=|s-t|)∧
      (∀t∈Ioo 0 D,c*(1-Real.cos (γreal t).2)≤t∧t≤C*(1-Real.cos (γreal t).2)∧
        c*(1+Real.cos (γreal t).2)≤D-t∧D-t≤C*(1+Real.cos (γreal t).2)):=by
  intro γreal
  have hpar(t:ℝ)(ht:t∈Ioo 0 D):0<(areaElapsedParameter D t).val∧(areaElapsedParameter D t).val<1:=by
    rw [areaElapsedParameter_val hD ht]
    exact ⟨div_pos ht.1 hD,(div_lt_iff₀ hD).mpr (by simpa using ht.2)⟩
  have hmul(t:ℝ)(ht:t∈Ioo 0 D):D*(areaElapsedParameter D t).val=t:=by
    rw [areaElapsedParameter_val hD ht]
    field_simp [hD.ne']
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have H:=htime (areaElapsedParameter D t) (hpar t ht).1 (hpar t ht).2
    exact ⟨mem_univ _,⟨H.1,H.2.1⟩⟩
  · intro s hs t ht
    have H:=hisom (areaElapsedParameter D s) (areaElapsedParameter D t)
      (hpar s hs).1 (hpar s hs).2 (hpar t ht).1 (hpar t ht).2
    change finiteAreaDistance 1 F infiniteAreaStrip (γreal s) (γreal t)=_ at H
    rw [H,areaElapsedParameter_val hD hs,areaElapsedParameter_val hD ht,←sub_div,abs_div,abs_of_pos hD]
    field_simp [hD.ne']
  · intro t ht
    have H:=htime (areaElapsedParameter D t) (hpar t ht).1 (hpar t ht).2
    rw [hmul t ht] at H
    exact ⟨H.2.2.1,H.2.2.2.1,H.2.2.2.2.1,H.2.2.2.2.2.1⟩


/-- The regular smooth meridian of the original elapsed-time
isometry. All analytic profile hypotheses are discharged by the
actual represented family; the curve and its metric/time conditions
remain explicit. -/
theorem actualTranslatedCylinder_family_isometric_smooth_meridian
    {η Λ J a0 A δ c C D:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    (hc:0<c)(hC:0<C)(hD:0<D)
    {v:Fin 4→E₂→ℝ}(hv:v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A)
    (γ:AreaUnitInterval→OrbitPlane)
    (hlo:∀q∈infiniteAreaStrip,c*Real.sin q.2≤completionDensity (translatedCylinderComparisonFields J v) q)
    (hhi:∀q∈infiniteAreaStrip,completionDensity (translatedCylinderComparisonFields J v) q≤C*Real.sin q.2)
    (htime:∀s:AreaUnitInterval,0<s.val→s.val<1→
      0<(γ s).2∧(γ s).2<Real.pi∧
      c*(1-Real.cos (γ s).2)≤D*s.val∧D*s.val≤C*(1-Real.cos (γ s).2)∧
      c*(1+Real.cos (γ s).2)≤D-D*s.val∧D-D*s.val≤C*(1+Real.cos (γ s).2)∧
      finiteAreaDistance 1 (translatedCylinderComparisonFields J v) infiniteAreaStrip (0,0) (γ s)=D*s.val∧
      finiteAreaDistance 1 (translatedCylinderComparisonFields J v) infiniteAreaStrip (γ s) (0,Real.pi)=D*(1-s.val))
    (hisom:∀s t:AreaUnitInterval,0<s.val→s.val<1→0<t.val→t.val<1→
      finiteAreaDistance 1 (translatedCylinderComparisonFields J v) infiniteAreaStrip (γ s) (γ t)=D*|s.val-t.val|):
    let F:=translatedCylinderComparisonFields J v
    let γreal:=areaElapsedCurve γ D
    ∃R>0,∃(x₀ x₁:ℝ)(β:ℝ→OrbitPlane),
      x₀∈Ioo (-R) R∧x₁∈Ioo (-R) R∧
      (∀t∈Icc 0 1,ContDiffAt ℝ ∞ β t)∧
      β 0=(x₀,0)∧β 1=(x₁,Real.pi)∧
      MapsTo β (Icc 0 1) (Ioo (-R) R×ˢIcc 0 Real.pi)∧
      MapsTo β (Ioo 0 1) (Ioo (-R) R×ˢIoo 0 Real.pi)∧
      (∀t∈Icc 0 1,deriv β t≠0)∧
      (deriv β 0).1=0∧0<(deriv β 0).2∧(deriv β 1).1=0∧0<(deriv β 1).2∧
      (∀s∈Ioo 0 D,∃t∈Ioo 0 1,β t=γreal s)∧
      (∀t∈Ioo 0 1,β t=γreal ((Real.sqrt D*Real.sin ((Real.pi/2)*t))^2))∧
      (∫t in (0:ℝ)..1,areaSpeed 1 F (β t) (deriv β t))=D :=by
  intro F γreal
  obtain ⟨_,hr,_⟩:=actualTranslatedCylinderLimitFamily_boundary hΛ hJ hδ hδπ hη hηπ ha0 hv
  have hs:=hv.1
  have hf:=hv.2.1
  obtain ⟨As,Ae0,Aeπ,Apos,_,Afactor⟩:=translatedCylinder_globalAreaFactor (J:=J) hη hηπ hs hf hr
  let G:=polarFoldExtension (translatedCylinderAreaFactor v)
  obtain ⟨_,_,_,_,_,hk⟩:=translatedCylinder_geometry_regular (J:=J) hη hηπ hs hf hr
  have axisPos(x:ℝ):0<G (x,0)∧0<G (x,Real.pi):=
    ⟨Apos _ ⟨mem_univ _,⟨le_rfl,Real.pi_pos.le⟩⟩,Apos _ ⟨mem_univ _,⟨Real.pi_pos.le,le_rfl⟩⟩⟩
  have eπ(x y:ℝ):G (x,Real.pi-y)=G (x,Real.pi+y):=by
    have E:=Aeπ x (Real.pi+y)
    rw [show 2*Real.pi-(Real.pi+y)=Real.pi-y by ring] at E
    exact E
  have hF:ContinuousOn (completionDensity F) infiniteAreaStrip:=by
    apply (((Real.contDiff_sin.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : OrbitPlane→ℝ))).mul As).continuous.continuousOn).congr
    intro p hp
    exact Afactor p hp
  obtain ⟨B,hB,HB⟩:=fixedSpin_translatedLimit_weight_derivative_bound (A:=A) hΛ hJ hδ hδπ hη
  obtain ⟨_,_,Q,hQ⟩:=hv
  have hb:=HB Q.S Q.T Q.c Q.cosmological Q.spin Q.left_ceiling Q.right_ceiling
    Q.left_escape Q.right_escape v hs hQ
  obtain ⟨hγ,hisom',htime'⟩:=areaElapsedCurve_actual hD F γ htime hisom
  exact infiniteAreaStrip_isometric_smooth_meridian hc hC hB hD F G As Ae0 eπ axisPos
    Afactor hF hlo hhi (fun q hq=>hb q ⟨hq.1,Ioo_subset_Icc_self hq.2⟩) hk γreal hγ hisom' htime'

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
