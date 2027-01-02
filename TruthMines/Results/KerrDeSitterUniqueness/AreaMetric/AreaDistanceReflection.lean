module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OppositeAxisReflection
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisDistanceAsymptotic
import Mathlib.Tactic

/-! # The actual compact area length and distance are reflection invariant

The reflection transports every finite smooth chain with exactly
the same length, including the collapsed axis arcs. Applying its
involution gives equality of the genuine infima, so the opposite
axis uses the same distance parameter rather than a new metric
or prescribed local asymptotic. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem reflected_areaSpeed (c μ:ℝ)(F:Fields)(q v:Plane):
    areaSpeed μ (reflectedAreaFields c F) (verticalReflect c q) (verticalReflectLinear v)=areaSpeed μ F q v:=by
  simp only [areaSpeed,reflectedAreaFields_density,verticalReflect_involutive c q,verticalReflectLinear_apply,neg_sq]

theorem reflected_areaArcLength (c μ:ℝ)(F:Fields){γ:ℝ→Plane}
    (reg:∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ t):
    areaArcLength μ (reflectedAreaFields c F) (fun t=>verticalReflect c (γ t))=areaArcLength μ F γ:=by
  unfold areaArcLength
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have D:HasDerivAt (fun t:ℝ=>verticalReflect c (γ t))
      (verticalReflectLinear (deriv γ t)) t:=
    (verticalReflect_deriv c (γ t)).comp_hasDerivAt t
      ((reg t ht).differentiableAt (by norm_num)).hasDerivAt
  change ENNReal.ofReal (areaSpeed μ (reflectedAreaFields c F) (verticalReflect c (γ t))
    (deriv (fun t=>verticalReflect c (γ t)) t))=ENNReal.ofReal (areaSpeed μ F (γ t) (deriv γ t))
  rw [D.deriv,reflected_areaSpeed]

theorem reflected_areaChain (c:ℝ){μ:ℝ}{F:Fields}{D:Set Plane}
    {p q:Plane}{l:ℝ≥0∞}(h:HasAreaChain μ F D p q l):
    HasAreaChain μ (reflectedAreaFields c F) (verticalReflect c '' D)
      (verticalReflect c p) (verticalReflect c q) l := by
  induction h with
  | stationary hp=>exact .stationary (mem_image_of_mem _ hp)
  | arc γ reg img=>
    let β:=fun t:ℝ=>verticalReflect c (γ t)
    have R(t:ℝ)(ht:t∈Icc 0 1):ContDiffAt ℝ 1 β t:=
      ((verticalReflect_smooth c).contDiffAt.of_le (by simp)).comp t (reg t ht)
    have I:MapsTo β (Icc 0 1) (verticalReflect c '' D):=fun t ht=>mem_image_of_mem _ (img ht)
    have A:=HasAreaChain.arc (μ:=μ) (F:=reflectedAreaFields c F) β R I
    rw [show areaArcLength μ (reflectedAreaFields c F) β=areaArcLength μ F γ from reflected_areaArcLength c μ F reg] at A
    exact A
  | reverse h ih=>exact ih.reverse
  | join h k ih ik=>exact ih.join ik

theorem reflected_areaFields_involutive (c:ℝ)(F:Fields):
    reflectedAreaFields c (reflectedAreaFields c F)=F := by
  cases F
  unfold reflectedAreaFields
  congr 1 <;> funext q <;> dsimp only <;> rw [verticalReflect_involutive c q]

theorem reflected_domain_involutive (c:ℝ)(D:Set Plane):
    verticalReflect c '' (verticalReflect c '' D)=D:=by
  ext q
  constructor
  · rintro ⟨x,⟨y,hy,rfl⟩,rfl⟩
    simpa only [verticalReflect_involutive c y] using hy
  · intro h
    exact ⟨verticalReflect c q,mem_image_of_mem _ h,verticalReflect_involutive c q⟩

theorem reflected_areaDistance (c μ:ℝ)(F:Fields)(D:Set Plane)(p q:Plane):
    areaDistance μ (reflectedAreaFields c F) (verticalReflect c '' D) (verticalReflect c p) (verticalReflect c q)=
      areaDistance μ F D p q := by
  have lower(F:Fields)(D:Set Plane)(p q:Plane):
      areaDistance μ (reflectedAreaFields c F) (verticalReflect c '' D) (verticalReflect c p) (verticalReflect c q)≤
        areaDistance μ F D p q:=
    le_iInf fun r=>areaDistance_le (reflected_areaChain c r.property)
  apply le_antisymm (lower F D p q)
  have H:=lower (reflectedAreaFields c F) (verticalReflect c '' D) (verticalReflect c p) (verticalReflect c q)
  rwa [reflected_areaFields_involutive,reflected_domain_involutive,verticalReflect_involutive c p,verticalReflect_involutive c q] at H

theorem flip_rectangle (a b c:ℝ)(c0:0≤c):
    verticalReflect c '' (Icc a b×ˢIcc 0 c)=Icc a b×ˢIcc 0 c := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨hq.1,⟨sub_nonneg.mpr hq.2.2,sub_le_self _ hq.2.1⟩⟩
  · intro hp
    exact ⟨verticalReflect c p,⟨hp.1,⟨sub_nonneg.mpr hp.2.2,sub_le_self _ hp.2.1⟩⟩,verticalReflect_involutive c p⟩

theorem reflected_rect_finiteDistance (a b c μ:ℝ)(c0:0≤c)(F:Fields)(p q:Plane):
    finiteAreaDistance μ (reflectedAreaFields c F) (Icc a b×ˢIcc 0 c) (verticalReflect c p) (verticalReflect c q)=
      finiteAreaDistance μ F (Icc a b×ˢIcc 0 c) p q := by
  unfold finiteAreaDistance
  conv_lhs=>rw [←flip_rectangle a b c c0]
  rw [reflected_areaDistance]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
