module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ArcSubdivision
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic

/-! # Smooth scalar tests for intrinsic area distances

Integration of the actual differential along every admissible smooth
arc bounds the variation of a scalar function by its area length.
The estimate survives reverse traversal, concatenation, and passage
to the infimum. It is the tool for comparing the singular area distance
with coordinate topology away from the collapsed axes. -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

private theorem test_arc {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    (hF : ContinuousOn (completionDensity F) D) {u:OrbitPlane→ℝ}
    (hu : ∀ t∈D, ContDiffAt ℝ 1 u t) {C : ℝ} (_hC : 0≤C)
    (bnd : ∀ z∈D, ∀ v:OrbitPlane, |fderiv ℝ u z v|≤C*areaSpeed μ F z v)
    {γ : ℝ→OrbitPlane} (h : ∀ t∈Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hD : MapsTo γ (Icc 0 1) D) :
    |u (γ 1)-u (γ 0)| ≤ C*(areaArcLength μ F γ).toReal := by
  let g:=fun t=>u (γ t)
  have reg (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : ContDiffAt ℝ 1 g t :=
    (hu _ (hD ht)).comp t (h t ht)
  have I:ContinuousOn (fun t=>areaSpeed μ F (γ t) (deriv γ t)) (Icc (0:ℝ) 1) :=
    speed_continuous μ F hF h hD
  have H (t:ℝ) (ht:t∈Ioo (0:ℝ) 1) :
      ‖deriv g t‖≤C*areaSpeed μ F (γ t) (deriv γ t) := by
    have d := (h t (Ioo_subset_Icc_self ht)).differentiableAt (by norm_num)
    have e := (hu _ (hD (Ioo_subset_Icc_self ht))).differentiableAt (by norm_num)
    have dg : HasDerivAt g (fderiv ℝ u (γ t) (deriv γ t)) t :=
      e.hasFDerivAt.comp_hasDerivAt t d.hasDerivAt
    rw [dg.deriv,Real.norm_eq_abs]
    exact bnd _ (hD (Ioo_subset_Icc_self ht)) _
  have L:=norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
    (hfc:=fun t ht=>(reg t ht).continuousAt.continuousWithinAt)
    (hfd:=fun t ht=>(reg t (Ioo_subset_Icc_self ht)).differentiableAt (by norm_num) |>.differentiableWithinAt)
    (ae_of_all _ H) ((I.intervalIntegrable_of_Icc (μ:=volume) zero_le_one).const_mul C)
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul] at L
  rw [areaArcLength_eq_integral μ F hF h hD,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg zero_le_one (fun s _=>areaSpeed_nonneg μ F _ _))]
  exact L

theorem HasAreaChain.test_bound {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    (hF : ContinuousOn (completionDensity F) D) {u:OrbitPlane→ℝ}
    (hu : ∀ t∈D, ContDiffAt ℝ 1 u t) {C : ℝ} (hC : 0≤C)
    (bnd : ∀ z∈D, ∀ v:OrbitPlane, |fderiv ℝ u z v|≤C*areaSpeed μ F z v)
    {p q : OrbitPlane} {l : ℝ≥0∞} (h : HasAreaChain μ F D p q l) :
    |u q-u p|≤C*l.toReal := by
  induction h with
  | stationary hp => simp
  | arc γ h hD => exact test_arc hF hu hC bnd h hD
  | reverse h ih => rwa [abs_sub_comm]
  | @join p q r l m h g ih ih' =>
    rw [ENNReal.toReal_add (h.finite hF) (g.finite hF)]
    calc _ = |(u r-u q)+(u q-u p)| := by congr 1;ring
         _ ≤ _ := (abs_add_le _ _).trans (by linarith only [ih,ih'])

/-- A differential dominated by the area line element gives a global
pseudodistance comparison, even for curves passing through either axis. -/
theorem areaDistance_test_bound {μ : ℝ} {F : Fields} {D : Set OrbitPlane}
    (hF : ContinuousOn (completionDensity F) D) {u:OrbitPlane→ℝ}
    (hu : ∀ t∈D, ContDiffAt ℝ 1 u t) {C : ℝ} (hC : 0≤C)
    (bnd : ∀ z∈D, ∀ v:OrbitPlane, |fderiv ℝ u z v|≤C*areaSpeed μ F z v)
    {p q : OrbitPlane} (fin : areaDistance μ F D p q≠⊤) :
    |u q-u p|≤C*(areaDistance μ F D p q).toReal := by
  let r:=(areaDistance μ F D p q).toReal
  have hε (ε:ℝ) (he:0<ε) : |u q-u p|≤C*(r+ε) := by
    have r0:0≤r:=ENNReal.toReal_nonneg
    have LT : areaDistance μ F D p q<ENNReal.ofReal (r+ε) := by
      rw [←ENNReal.ofReal_toReal fin]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ he)
    obtain ⟨⟨l,h⟩,hl⟩:=iInf_lt_iff.mp LT
    have ln:=h.finite hF
    have B: l.toReal<r+ε := by
      simpa only [ENNReal.toReal_ofReal (show 0≤r+ε by positivity)] using
        (ENNReal.toReal_lt_toReal ln ENNReal.ofReal_ne_top).2 hl
    exact (h.test_bound hF hu hC bnd).trans (mul_le_mul_of_nonneg_left B.le hC)
  change |u q-u p|≤C*r
  by_contra! h
  let ε:=(|u q-u p|-C*r)/(2*(C+1))
  have hpε:0<ε := by dsimp [ε]; positivity
  have e:2*(C+1)*ε=|u q-u p|-C*r := by dsimp [ε];field_simp [show C+1≠0 by positivity]
  nlinarith only [hε ε hpε,e,mul_nonneg hC hpε.le,hpε]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
