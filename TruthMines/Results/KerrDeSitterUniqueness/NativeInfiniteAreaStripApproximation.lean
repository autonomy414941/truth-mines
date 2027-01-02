/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaGeodesicMetric
import Mathlib.Tactic

/-! # Finite windows approximate the genuine infinite-strip area distance

The intrinsic length is the existing infimum over finite chains of
actual C1 arcs. Every such chain has bounded longitudinal image.
Consequently the true infinite-strip pole-to-pole infimum is
approached by exact finite-window distance-realizing paths.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

def infiniteAreaStrip:Set OrbitPlane:=(univ:Set ℝ)×ˢIcc 0 Real.pi

def finiteAreaStrip (R:ℝ):Set OrbitPlane:=Icc (-R) R×ˢIcc 0 Real.pi

theorem finiteAreaStrip_subset (R:ℝ):finiteAreaStrip R⊆infiniteAreaStrip:=
  fun _ hz=>⟨mem_univ _,hz.2⟩

theorem finiteAreaStrip_mono {R S:ℝ}(h:R≤S):finiteAreaStrip R⊆finiteAreaStrip S:=
  fun z hz=>⟨⟨(neg_le_neg h).trans hz.1.1,hz.1.2.trans h⟩,hz.2⟩

/-- The actual finite chain is unchanged when the permitted domain is
enlarged. Its speed integrals do not depend on the containing set. -/
theorem HasAreaChain.domain_mono {μ:ℝ}{F:Fields}{D E:Set OrbitPlane}
    {p q:OrbitPlane}{l:ℝ≥0∞}(h:HasAreaChain μ F D p q l)(hDE:D⊆E):
    HasAreaChain μ F E p q l:=by
  induction h with
  | stationary hp=>exact .stationary (hDE hp)
  | arc γ reg img=>exact .arc γ reg (fun t ht=>hDE (img ht))
  | reverse _ ih=>exact .reverse ih
  | join _ _ ih ij=>exact .join ih ij

theorem areaDistance_domain_anti (μ:ℝ)(F:Fields){D E:Set OrbitPlane}
    (hDE:D⊆E)(p q:OrbitPlane):
    areaDistance μ F E p q≤areaDistance μ F D p q:=by
  unfold areaDistance
  apply le_iInf
  intro l
  exact areaDistance_le (l.property.domain_mono hDE)

/-- Compactness of the images of the finitely many actual smooth arcs
puts the whole chain, with its unchanged length, in one finite box. -/
theorem HasAreaChain.finite_strip {μ:ℝ}{F:Fields}{p q:OrbitPlane}{l:ℝ≥0∞}
    (h:HasAreaChain μ F infiniteAreaStrip p q l):
    ∃R>0,HasAreaChain μ F (finiteAreaStrip R) p q l:=by
  induction h with
  | @stationary p hp=>
    let R:=|p.1|+1
    refine ⟨R,by dsimp [R];positivity,.stationary ?_⟩
    have hb:|p.1|≤R:=by dsimp [R];linarith
    exact ⟨abs_le.mp hb,hp.2⟩
  | arc γ reg img=>
    have hc:ContinuousOn (fun t=>(γ t).1) (Icc (0:ℝ) 1):=
      fun t ht=>(continuous_fst.continuousAt.comp (reg t ht).continuousAt).continuousWithinAt
    obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hc
    let R:=|M|+1
    refine ⟨R,by dsimp [R];positivity,.arc γ reg ?_⟩
    intro t ht
    have H:|(γ t).1|≤R:=by
      have E:=hM t ht
      rw [Real.norm_eq_abs] at E
      exact E.trans ((le_abs_self M).trans (by dsimp [R];linarith))
    exact ⟨abs_le.mp H,(img ht).2⟩
  | reverse _ ih=>
    obtain ⟨R,hR,h⟩:=ih
    exact ⟨R,hR,.reverse h⟩
  | join _ _ ih ij=>
    obtain ⟨R,hR,h⟩:=ih
    obtain ⟨S,hS,g⟩:=ij
    refine ⟨max R S,hR.trans_le (le_max_left _ _),.join ?_ ?_⟩
    · exact h.domain_mono (finiteAreaStrip_mono (le_max_left _ _))
    · exact g.domain_mono (finiteAreaStrip_mono (le_max_right _ _))

private theorem finite_strip_north {R:ℝ}(hR:0≤R):(0,0)∈finiteAreaStrip R:=by
  exact ⟨⟨by linarith,hR⟩,⟨le_rfl,Real.pi_pos.le⟩⟩

private theorem finite_strip_south {R:ℝ}(hR:0≤R):(0,Real.pi)∈finiteAreaStrip R:=by
  exact ⟨⟨by linarith,hR⟩,⟨Real.pi_pos.le,le_rfl⟩⟩

/-- The infinite-strip area distance is finite, and the existing
finite-rectangle distances genuinely approximate it from above. -/
theorem infiniteAreaStrip_finite_approximation {F:Fields}
    (hF:ContinuousOn (completionDensity F) infiniteAreaStrip){ε:ℝ}(hε:0<ε):
    let d:=finiteAreaDistance 1 F infiniteAreaStrip (0,0) (0,Real.pi)
    areaDistance 1 F infiniteAreaStrip (0,0) (0,Real.pi)≠⊤ ∧
    ∃R>0,let dR:=finiteAreaDistance 1 F (finiteAreaStrip R) (0,0) (0,Real.pi)
      d≤dR∧dR<d+ε:=by
  intro d
  have hreg:ContinuousOn (completionDensity F) (finiteAreaStrip 1):=hF.mono (finiteAreaStrip_subset 1)
  obtain ⟨B,hB⟩:=exists_areaDistance_bound (μ:=1)
    ((convex_Icc (-1:ℝ) 1).prod (convex_Icc 0 Real.pi)) (isCompact_Icc.prod isCompact_Icc) hreg
  have hn:=finite_strip_north (R:=1) (by norm_num)
  have hs:=finite_strip_south (R:=1) (by norm_num)
  have fin:areaDistance 1 F infiniteAreaStrip (0,0) (0,Real.pi)≠⊤:=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((areaDistance_domain_anti 1 F (finiteAreaStrip_subset 1) _ _).trans
        (hB _ hn _ hs))
  have d0:0≤d:=ENNReal.toReal_nonneg
  have lt:areaDistance 1 F infiniteAreaStrip (0,0) (0,Real.pi)<ENNReal.ofReal (d+ε):=by
    calc
      _=ENNReal.ofReal d:=(ENNReal.ofReal_toReal fin).symm
      _<_:=ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (lt_add_of_pos_right _ hε)
  obtain ⟨⟨l,chain⟩,hl⟩:=iInf_lt_iff.mp lt
  obtain ⟨R,hR,hchain⟩:=chain.finite_strip
  let dR:=finiteAreaDistance 1 F (finiteAreaStrip R) (0,0) (0,Real.pi)
  have lfin:l≠⊤:=ne_top_of_lt hl
  have dfin:areaDistance 1 F (finiteAreaStrip R) (0,0) (0,Real.pi)≠⊤:=
    ne_top_of_le_ne_top lfin (areaDistance_le hchain)
  have lower:d≤dR:=ENNReal.toReal_mono dfin
    (areaDistance_domain_anti 1 F (finiteAreaStrip_subset R) _ _)
  have upper:dR≤l.toReal:=ENNReal.toReal_mono lfin (areaDistance_le hchain)
  have ht:l.toReal<d+ε:=by
    rw [←ENNReal.toReal_ofReal (show 0≤d+ε by positivity)]
    exact (ENNReal.toReal_lt_toReal lfin ENNReal.ofReal_ne_top).2 hl
  exact ⟨fin,R,hR,lower,upper.trans_lt ht⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
end
