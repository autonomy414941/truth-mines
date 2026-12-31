/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistFiniteOrder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeConductivityMaximum
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSignPathComponents
import Mathlib.Tactic

/-! # Actual twist level topology on the closed orbit rectangle

The interior and nonsingular horizon conductivity charts exclude
local extrema at every point away from the polar edges. The prescribed
distinct polar values then give the strict twist range and connected
strict sublevel and superlevel sets. These are genuine paths in the
closed rectangle, not assumptions about abstract nodal sets.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem extremum_pullback {E:Type*}[TopologicalSpace E]
    {f:OrbitPlane→ℝ}{p:OrbitPlane}{z:E}{ψ:E→OrbitPlane}
    (hψ:ContinuousAt ψ z)(he:ψ z=p)(hsub:∀ᶠ w in 𝓝 z,ψ w∈closedOrbitRect2):
    (IsLocalMaxOn f closedOrbitRect2 p→IsLocalMax (f∘ψ) z)∧
      (IsLocalMinOn f closedOrbitRect2 p→IsLocalMin (f∘ψ) z):=by
  have H:Tendsto ψ (𝓝 z) (𝓝[closedOrbitRect2] p):=by
    rw [nhdsWithin]
    exact tendsto_inf.mpr ⟨he ▸ hψ.tendsto,tendsto_principal.mpr hsub⟩
  constructor
  · intro h
    have E:∀ᶠ w in 𝓝[closedOrbitRect2] p,f w≤f p:=h
    change ∀ᶠ w in 𝓝 z,f (ψ w)≤f (ψ z)
    rw [he]
    exact H.eventually E
  · intro h
    have E:∀ᶠ w in 𝓝[closedOrbitRect2] p,f p≤f w:=h
    change ∀ᶠ w in 𝓝 z,f (ψ z)≤f (ψ w)
    rw [he]
    exact H.eventually E

theorem nativeTwist_noLocalExt (S:Space)(Q:GlobalTwist S)(hJ:Q.J≠0){p:OrbitPlane}
    (hp:p∈closedOrbitRect2)(hy:p.2∈Ioo (0:ℝ) Real.pi):
    ¬IsLocalMaxOn Q.Y closedOrbitRect2 p∧¬IsLocalMinOn Q.Y closedOrbitRect2 p:=by
  by_cases hx:p.1∈Ioo (0:ℝ) Real.pi
  · let z:=meridianVector2 (S.μ*p.1) p.2
    let U:=interiorDomain2 S
    let a:=interiorConductivity2 S
    let u:=interiorTwist2 S Q
    let ψ:=horizonOrbit S false∘euclideanPlane
    have zU:z∈U:=by
      change euclideanPlane z∈Ioo 0 (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi
      rw [meridianVector2_apply]
      exact ⟨⟨mul_pos S.μ_pos hx.1,mul_lt_mul_of_pos_left hx.2 S.μ_pos⟩,hy⟩
    have pc:Continuous ψ:=(horizonOrbit_smooth S false).continuous.comp euclideanPlane.continuous
    have Pe:ψ z=p:=by
      change horizonOrbit S false (euclideanPlane z)=p
      rw [meridianVector2_apply]
      ext <;> simp [horizonOrbit,S.μ_pos.ne']
    have Ph:∀ᶠ w in 𝓝 z,ψ w∈closedOrbitRect2:=by
      filter_upwards [(interiorDomain2_open S).mem_nhds zU] with w hw
      have H:euclideanPlane w∈Ioo 0 (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi:=hw
      exact horizonOrbit_closed S false (Ioo_subset_Icc_self H.1) (Ioo_subset_Icc_self H.2)
    have K:=extremum_pullback (f:=Q.Y) pc.continuousAt Pe Ph
    have HC:=interiorDomain2_convex S
    have AS:=interiorConductivity2_smoothOn S
    have US:ContDiffOn ℝ ∞ u U:=(interiorTwist2_smooth S Q).contDiffOn
    have AP:∀w∈U,0<a w:=fun _ h=>interiorConductivity2_pos S h
    have AE:∀w∈U,conductivityDiv a u w=0:=fun _ h=>interiorConductivity2_equation S Q h
    obtain ⟨w,hw,hnc⟩:=interiorTwist2_nonconstant S Q hJ z
    constructor
    · intro hm
      exact hnc (conductivity_localMax_const (by norm_num : 2≤2) (interiorDomain2_open S)
        HC.isPreconnected AS US AP AE zU (K.1 hm) w hw)
    · intro hm
      exact hnc (conductivity_localMin_const (by norm_num : 2≤2) (interiorDomain2_open S)
        HC.isPreconnected AS US AP AE zU (K.2 hm) w hw)
  · have hends:p.1=0∨p.1=Real.pi:=by
      rcases lt_or_eq_of_le hp.1.1 with h|h
      · right
        rcases lt_or_eq_of_le hp.1.2 with H|H
        · exact (hx ⟨h,H⟩).elim
        · exact H
      · exact Or.inl h.symm
    obtain ⟨right,he⟩:∃right:Bool,horizonOrbit S right (0,p.2)=p:=by
      rcases hends with hx|hx
      · exact ⟨false,by ext <;> simp [horizonOrbit,hx]⟩
      · exact ⟨true,by ext <;> simp [horizonOrbit,hx]⟩
    let z:=axisVector3 p.2
    let U:=horizonCylinder3 S
    let a:=horizonConductivity3 S right
    let u:=horizonTwist3 S Q right
    let ψ:=horizonOrbit S right∘radialPoint
    have zU:z∈U:=axisVector3_mem S hy
    have pc:Continuous ψ:=(horizonOrbit_smooth S right).continuous.comp radialPoint_continuous
    have Pe:ψ z=p:=by
      change horizonOrbit S right (radialPoint z)=p
      unfold radialPoint
      rw [axisVector3_radial,norm_zero,axisVector3_last,he]
    have Ph:∀ᶠ w in 𝓝 z,ψ w∈closedOrbitRect2:=by
      filter_upwards [(horizonCylinder3_open S).mem_nhds zU] with w hw
      have H:‖radialProj w‖<S.μ*Real.pi∧w 2∈Ioo (0:ℝ) Real.pi:=(horizonCylinder3_mem S w).mp hw
      exact horizonOrbit_closed S right ⟨norm_nonneg _,H.1.le⟩ (Ioo_subset_Icc_self H.2)
    have K:=extremum_pullback (f:=Q.Y) pc.continuousAt Pe Ph
    have HC:=horizonCylinder3_convex S
    have AS:=horizonConductivity3_smoothOn S right
    have US:ContDiffOn ℝ ∞ u U:=(horizonTwist3_smooth S Q right).contDiffOn
    have AP:∀w∈U,0<a w:=fun _ h=>horizonConductivity3_pos S right h
    have AE:∀w∈U,conductivityDiv a u w=0:=fun _ h=>horizonConductivity3_equation S Q right h
    obtain ⟨w,hw,hnc⟩:=horizonTwist3_nonconstant S Q right hJ z
    constructor
    · intro hm
      exact hnc (conductivity_localMax_const (by norm_num : 2≤3) (horizonCylinder3_open S)
        HC.isPreconnected AS US AP AE zU (K.1 hm) w hw)
    · intro hm
      exact hnc (conductivity_localMin_const (by norm_num : 2≤3) (horizonCylinder3_open S)
        HC.isPreconnected AS US AP AE zU (K.2 hm) w hw)

theorem closedRectangle_compact:IsCompact closedOrbitRect2:=isCompact_Icc.prod isCompact_Icc
theorem closedRectangle_convex:Convex ℝ closedOrbitRect2:=(convex_Icc _ _).prod (convex_Icc _ _)

theorem nativeTwist_range_strict (S:Space)(Q:GlobalTwist S)(hJ:Q.J≠0){p:OrbitPlane}
    (hp:p∈closedOrbitRect2)(hy:p.2∈Ioo (0:ℝ) Real.pi):
    -4*|Q.J|<Q.Y p∧Q.Y p<4*|Q.J|:=by
  have z:(0,0)∈closedOrbitRect2:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  obtain ⟨a,ha,hmax⟩:=closedRectangle_compact.exists_isMaxOn ⟨(0,0),z⟩ Q.smooth.continuous.continuousOn
  obtain ⟨b,hb,hmin⟩:=closedRectangle_compact.exists_isMinOn ⟨(0,0),z⟩ Q.smooth.continuous.continuousOn
  have getEnd {q:OrbitPlane}(hq:q∈closedOrbitRect2)
      (H: IsLocalMaxOn Q.Y closedOrbitRect2 q∨IsLocalMinOn Q.Y closedOrbitRect2 q):
      q.2=0∨q.2=Real.pi:=by
    by_contra! h
    have hy:q.2∈Ioo (0:ℝ) Real.pi:=⟨lt_of_le_of_ne hq.2.1 (Ne.symm h.1),
      lt_of_le_of_ne hq.2.2 h.2⟩
    exact H.elim (nativeTwist_noLocalExt S Q hJ hq hy).1 (nativeTwist_noLocalExt S Q hJ hq hy).2
  have amax:IsLocalMaxOn Q.Y closedOrbitRect2 a:=by
    change ∀ᶠ q in 𝓝[closedOrbitRect2] a,Q.Y q≤Q.Y a
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hmax hq
  have bmin:IsLocalMinOn Q.Y closedOrbitRect2 b:=by
    change ∀ᶠ q in 𝓝[closedOrbitRect2] b,Q.Y b≤Q.Y q
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hmin hq
  have ai:Q.Y a≤4*|Q.J|:=by
    have E:=getEnd ha (Or.inl amax)
    rcases a with ⟨x,y⟩
    change y=0∨y=Real.pi at E
    rcases E with rfl|rfl
    · rw [Q.axisLeft]
      linarith [neg_le_abs Q.J]
    · rw [Q.axisRight]
      linarith [le_abs_self Q.J]
  have bi:-4*|Q.J|≤Q.Y b:=by
    have E:=getEnd hb (Or.inr bmin)
    rcases b with ⟨x,y⟩
    change y=0∨y=Real.pi at E
    rcases E with rfl|rfl
    · rw [Q.axisLeft]
      linarith [le_abs_self Q.J]
    · rw [Q.axisRight]
      linarith [neg_le_abs Q.J]
  have ap:Q.Y p<Q.Y a:=by
    refine lt_of_le_of_ne (hmax hp) ?_
    intro eq
    apply (nativeTwist_noLocalExt S Q hJ hp hy).1
    change ∀ᶠ q in 𝓝[closedOrbitRect2] p,Q.Y q≤Q.Y p
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [eq]
    exact hmax hq
  have bp:Q.Y b<Q.Y p:=by
    refine lt_of_le_of_ne (hmin hp) ?_
    intro eq
    apply (nativeTwist_noLocalExt S Q hJ hp hy).2
    change ∀ᶠ q in 𝓝[closedOrbitRect2] p,Q.Y p≤Q.Y q
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [←eq]
    exact hmin hq
  exact ⟨lt_of_le_of_lt bi bp,lt_of_lt_of_le ap ai⟩

theorem nativeTwist_signPaths_posJ (S:Space)(Q:GlobalTwist S)(hJ:0<Q.J){τ:ℝ}
    (hτ:-4*Q.J<τ)(hτ':τ<4*Q.J):
    IsPathConnected (closedOrbitRect2∩{p|τ<Q.Y p}) ∧
      IsPathConnected (closedOrbitRect2∩{p|Q.Y p<τ}):=by
  let A:=Icc (0:ℝ) Real.pi ×ˢ ({Real.pi}:Set ℝ)
  let B:=Icc (0:ℝ) Real.pi ×ˢ ({0}:Set ℝ)
  have Ap:IsPathConnected A:=((convex_Icc _ _).prod (convex_singleton _)).isPathConnected
    ⟨(0,Real.pi),⟨⟨le_rfl,Real.pi_pos.le⟩,rfl⟩⟩
  have Bp:IsPathConnected B:=((convex_Icc _ _).prod (convex_singleton _)).isPathConnected
    ⟨(0,0),⟨⟨le_rfl,Real.pi_pos.le⟩,rfl⟩⟩
  refine ⟨strictLevel_pathConnected closedRectangle_compact closedRectangle_convex
    Q.smooth.continuous Ap ?_ ?_,?_⟩
  · rintro ⟨x,y⟩ hy
    have Y:y=Real.pi:=hy.2
    subst y
    exact ⟨⟨hy.1,⟨Real.pi_pos.le,le_rfl⟩⟩,by rwa [mem_ofPred_eq,Q.axisRight]⟩
  · rintro ⟨x,y⟩ hp hval hmax
    have Y:y∈Icc (0:ℝ) Real.pi:=hp.2
    have ey:y=Real.pi:=by
      by_contra H
      have lo:0<y:=by
        refine lt_of_le_of_ne Y.1 ?_
        intro eq
        subst y
        rw [Q.axisLeft] at hval
        linarith
      exact (nativeTwist_noLocalExt S Q hJ.ne' hp ⟨lo,lt_of_le_of_ne Y.2 H⟩).1 hmax
    exact ⟨hp.1,ey⟩
  · have E:IsPathConnected (closedOrbitRect2∩{p| -τ< -Q.Y p}):=by
      apply strictLevel_pathConnected closedRectangle_compact closedRectangle_convex Q.smooth.continuous.neg Bp
      · rintro ⟨x,y⟩ hy
        have Y:y=0:=hy.2
        subst y
        refine ⟨⟨hy.1,⟨le_rfl,Real.pi_pos.le⟩⟩,?_⟩
        change -τ< -Q.Y (x,0)
        rw [Q.axisLeft]
        linarith
      · rintro ⟨x,y⟩ hp hval hmax
        have Y:y∈Icc (0:ℝ) Real.pi:=hp.2
        have ey:y=0:=by
          by_contra H
          have hi:y<Real.pi:=by
            refine lt_of_le_of_ne Y.2 ?_
            intro eq
            subst y
            change -τ< -Q.Y (x,Real.pi) at hval
            rw [Q.axisRight] at hval
            linarith
          have Hmin:IsLocalMinOn Q.Y closedOrbitRect2 (x,y):=by
            change ∀ᶠ q in 𝓝[closedOrbitRect2] (x,y),Q.Y (x,y)≤Q.Y q
            have HH:∀ᶠ q in 𝓝[closedOrbitRect2] (x,y),-Q.Y q≤ -Q.Y (x,y):=hmax
            filter_upwards [HH] with q hq
            linarith
          exact (nativeTwist_noLocalExt S Q hJ.ne' hp ⟨lt_of_le_of_ne Y.1 (Ne.symm H),hi⟩).2 Hmin
        exact ⟨hp.1,ey⟩
    convert E using 1
    ext p
    simp


theorem nativeTwist_signPaths_negJ (S:Space)(Q:GlobalTwist S)(hJ:Q.J<0){τ:ℝ}
    (hτ:4*Q.J<τ)(hτ':τ< -4*Q.J):
    IsPathConnected (closedOrbitRect2∩{p|τ<Q.Y p}) ∧
      IsPathConnected (closedOrbitRect2∩{p|Q.Y p<τ}):=by
  let A:=Icc (0:ℝ) Real.pi ×ˢ ({0}:Set ℝ)
  let B:=Icc (0:ℝ) Real.pi ×ˢ ({Real.pi}:Set ℝ)
  have Ap:IsPathConnected A:=((convex_Icc _ _).prod (convex_singleton _)).isPathConnected
    ⟨(0,0),⟨⟨le_rfl,Real.pi_pos.le⟩,rfl⟩⟩
  have Bp:IsPathConnected B:=((convex_Icc _ _).prod (convex_singleton _)).isPathConnected
    ⟨(0,Real.pi),⟨⟨le_rfl,Real.pi_pos.le⟩,rfl⟩⟩
  refine ⟨strictLevel_pathConnected closedRectangle_compact closedRectangle_convex
    Q.smooth.continuous Ap ?_ ?_,?_⟩
  · rintro ⟨x,y⟩ hy
    have Y:y=0:=hy.2
    subst y
    exact ⟨⟨hy.1,⟨le_rfl,Real.pi_pos.le⟩⟩,by rwa [mem_ofPred_eq,Q.axisLeft]⟩
  · rintro ⟨x,y⟩ hp hval hmax
    have Y:y∈Icc (0:ℝ) Real.pi:=hp.2
    have ey:y=0:=by
      by_contra H
      have hi:y<Real.pi:=by
        refine lt_of_le_of_ne Y.2 ?_
        intro eq
        subst y
        rw [Q.axisRight] at hval
        linarith
      exact (nativeTwist_noLocalExt S Q hJ.ne hp ⟨lt_of_le_of_ne Y.1 (Ne.symm H),hi⟩).1 hmax
    exact ⟨hp.1,ey⟩
  · have E:IsPathConnected (closedOrbitRect2∩{p| -τ< -Q.Y p}):=by
      apply strictLevel_pathConnected closedRectangle_compact closedRectangle_convex Q.smooth.continuous.neg Bp
      · rintro ⟨x,y⟩ hy
        have Y:y=Real.pi:=hy.2
        subst y
        refine ⟨⟨hy.1,⟨Real.pi_pos.le,le_rfl⟩⟩,?_⟩
        change -τ< -Q.Y (x,Real.pi)
        rw [Q.axisRight]
        linarith
      · rintro ⟨x,y⟩ hp hval hmax
        have Y:y∈Icc (0:ℝ) Real.pi:=hp.2
        have ey:y=Real.pi:=by
          by_contra H
          have lo:0<y:=by
            refine lt_of_le_of_ne Y.1 ?_
            intro eq
            subst y
            change -τ< -Q.Y (x,0) at hval
            rw [Q.axisLeft] at hval
            linarith
          have Hmin:IsLocalMinOn Q.Y closedOrbitRect2 (x,y):=by
            change ∀ᶠ q in 𝓝[closedOrbitRect2] (x,y),Q.Y (x,y)≤Q.Y q
            have HH:∀ᶠ q in 𝓝[closedOrbitRect2] (x,y),-Q.Y q≤ -Q.Y (x,y):=hmax
            filter_upwards [HH] with q hq
            linarith
          exact (nativeTwist_noLocalExt S Q hJ.ne hp ⟨lo,lt_of_le_of_ne Y.2 H⟩).2 Hmin
        exact ⟨hp.1,ey⟩
    convert E using 1
    ext p
    simp

theorem nativeTwist_signPaths (S:Space)(Q:GlobalTwist S)(hJ:Q.J≠0){τ:ℝ}
    (hτ:-4*|Q.J|<τ)(hτ':τ<4*|Q.J|):
    IsPathConnected (closedOrbitRect2∩{p|τ<Q.Y p}) ∧
      IsPathConnected (closedOrbitRect2∩{p|Q.Y p<τ}):=by
  rcases lt_or_gt_of_ne hJ with H|H
  · rw [abs_of_neg H] at hτ hτ'
    exact nativeTwist_signPaths_negJ S Q H (by linarith) (by linarith)
  · rw [abs_of_pos H] at hτ hτ'
    exact nativeTwist_signPaths_posJ S Q H hτ hτ'

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
