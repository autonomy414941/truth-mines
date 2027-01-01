/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRadialDeficit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistTailSelection
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialThinCylinderGoodSet
import Mathlib.Tactic

/-! # True uniform decay of the relative twist down a corner

A positive tail supremum would produce actual positive
supersolution deficits. The thin-cylinder estimate yields a
fixed positive-measure deficit set; the two genuine radial
charts propagate its positive lower bound to the selected
near-maximizing point. This contradicts the vanishing deficit.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Equation (6.3), first in its squared formulation. The actual
polar normalization, collar bound and class are the same as in
the preceding genuine corner estimates. -/
theorem nativeCorner_twist_square_uniform_decay {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool)
    {ε:ℝ}(hε:0<ε):
    ∃tmin≥2,∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax→
      ∀θ∈Icc 0 (Real.pi/2),(logCornerB S T left north r0 (t,θ))^2≤ε:=by
  classical
  by_contra! hf
  have hfail:∀t0:ℝ,∃S:Space,∃T:GlobalTwist S,∃t≥t0,∃θ∈Icc 0 (Real.pi/2),
      S.Λ=Λ∧r0≤S.μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)∧
      nativePolarNormalization S T r0 δ B d≤Mmax∧
      ε<(logCornerB S T left north r0 (t,θ))^2:=by
    intro t0
    obtain ⟨S,T,t,ht,hS,hrx,hb,hM,θ,hθ,hval⟩:=hf (max t0 2) (le_max_right _ _)
    exact ⟨S,T,t,(le_max_left _ _).trans ht,θ,hθ,hS,hrx,hb,hM,hval⟩
  obtain ⟨L,hL,hLB,S,T,t,θ,hpar,htime,_hcenter,hlow,hwindow⟩:=
    nativeCorner_twist_tail_selection hr hry hrδ hB hε left north hfail
  obtain ⟨t₀,ht₀,N,hN,Hthin⟩:=nativeCorner_thin_radial_twist_uniform hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨t₁,ht₁,κ,hκ,Hdensity⟩:=nativeCornerEdgeDensity3_uniform_bounds
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let R:ℝ:=1/16
  let a:ℝ:=min (R/2) (L*R/(4*(N+1)))
  let μ:ℝ:=Real.pi*a^2*R/2
  let D:ℝ:=B^2+2
  let δ₀:ℝ:=L/(2*D)
  have hR:0<R:=by norm_num [R]
  have ha:0<a:=lt_min (by positivity) (div_pos (mul_pos hL hR) (by positivity))
  have haR:a≤R/2:=min_le_left _ _
  have haSmall:a≤L*R/(4*(N+1)):=min_le_right _ _
  have haπ:a≤Real.pi/3:=by have H:=Real.pi_gt_three; dsimp [R] at haR;linarith
  have hμ:0<μ:=by dsimp [μ];positivity
  have hD:0<D:=by dsimp [D];positivity
  have hδ₀:0<δ₀:=div_pos hL (by positivity)
  have hδ₀1:δ₀≤1:=(div_le_iff₀ (by positivity:0<2*D)).mpr (by dsimp [D];nlinarith [sq_nonneg B])
  obtain ⟨b,hb,Hharnack⟩:=cornerRadial_two_chart_harnack_lower hκ hδ₀ hδ₀1 hμ
  have hηLim:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmallLim:Tendsto (fun n:ℕ=>3*(1/((n:ℝ)+1))/D) atTop (𝓝 0):=by
    simpa using (hηLim.const_mul (3:ℝ)).div_const D
  have htime₀:∀ᶠ n in atTop,t₀≤t n:=(tendsto_atTop.1 htime) t₀
  have htime₁:∀ᶠ n in atTop,t₁≤t n:=(tendsto_atTop.1 htime) t₁
  have hs:∀ᶠ n:ℕ in atTop,3*(1/((n:ℝ)+1))/D<b:=(tendsto_order.1 hsmallLim).2 b hb
  obtain ⟨n,hnt₀,hnt₁,hnb⟩:=(htime₀.and (htime₁.and hs)).exists
  let η:ℝ:=1/((n:ℝ)+1)
  have hη:0<η:=by dsimp [η];positivity
  have hη1:η≤1:=by dsimp [η];apply (div_le_iff₀ (by positivity)).mpr; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨hS,hrx,hcoll,hM,hθ,htn⟩:=hpar n
  have ht:2≤t n:=ht₀.trans hnt₀
  have hrx':r0<(S n).μ*Real.pi:=by linarith [mul_pos (S n).μ_pos Real.pi_pos]
  let m:=nativeCornerRetainedReference (S n) (T n) left north r0 (t n)
  let A:=fun upper=>cornerEdgeDensity3 (S n) (T n) left north upper r0 (t n) m
  let h:=fun upper=>cornerRadialTwistDeficit (S n) (T n) left north upper r0 (t n) L η B
  let u:=cornerEdgeTwistSquare3 (S n) (T n) left north false r0 (t n)
  have hupper:∀upper z,z∈cornerEdgeRadialDomain3→
      cornerEdgeTwistSquare3 (S n) (T n) left north upper r0 (t n) z≤L+η:=by
    intro upper z hz
    change ‖radialProj z‖∈Ioo (-(Real.pi/3)) (Real.pi/3) ∧ z 2∈Ioo (-1/2:ℝ) (1/2) at hz
    have htime:|z 2|≤(n:ℝ)+2:=by
      exact abs_le.mpr ⟨by linarith [hz.2.1,Nat.cast_nonneg (α:=ℝ) n],
        by linarith [hz.2.2,Nat.cast_nonneg (α:=ℝ) n]⟩
    have hn:0≤‖radialProj z‖:=norm_nonneg _
    have hangle:cornerNormalOffset upper+cornerNormalSign upper*‖radialProj z‖∈Icc 0 (Real.pi/2):=by
      cases upper
      · change 0+1*‖radialProj z‖∈Icc 0 (Real.pi/2)
        simp only [one_mul,zero_add]
        exact ⟨hn,by linarith [hz.1.2,Real.pi_pos]⟩
      · change Real.pi/2+(-1)*‖radialProj z‖∈Icc 0 (Real.pi/2)
        exact ⟨by linarith [hz.1.2,Real.pi_pos],by linarith⟩
    rw [cornerEdgeTwistSquare3_apply]
    exact hwindow n (z 2) htime _ hangle
  have hlocal:=cornerRadialTwistDeficit_local_data (S n) (T n) left north
    hr hrx' hry ht hLB hη hη1 (Hdensity (S n) (T n) (t n) hnt₁ hS hrx hcoll hM) hupper
  have hswitch:∀z∈ball (cornerRadialMeridian (Real.pi/4) 0) R,
      h false (cornerRadialSwitch z)=h true z:=by
    intro z hz
    have H:=cornerRadialCenter_ball_subset (show 0≤Real.pi/4 by positivity) (le_rfl (a:=Real.pi/4))
    have hz':z∈cornerEdgeRadialDomain3:=H (ball_subset_ball (by linarith) hz)
    change ‖radialProj z‖∈Ioo (-(Real.pi/3)) (Real.pi/3) ∧ _ at hz'
    exact cornerRadialTwistDeficit_switch (S n) (T n) left north r0 (t n) L η B z
      (by linarith [hz'.1.2,Real.pi_pos])
  let K:=radialThinCylinder a (-R/2) (R/2)
  have hmass:=Hthin (S n) (T n) left north (t n) hnt₀ hrx hcoll hM
    ha haπ (show -1≤-R/2 by norm_num [R]) (show R/2≤1 by norm_num [R])
  have hu0:∀z,0≤u z:=by intro z;dsimp [u];rw [cornerEdgeTwistSquare3_apply];positivity
  have hum:Measurable u:=by
    unfold u cornerEdgeTwistSquare3 lift3 cornerEdgeTwistSquareProfile
    exact ((logCornerB_measurable (S n) (T n) left north r0).comp
      ((cornerEdgeOrbit_smooth false (t n)).continuous.measurable.comp radialPoint_continuous.measurable)).pow_const 2
  let G:=K∩{z|u z≤L/2}
  have hG:=radialThinCylinder_good_set ha hR hL hN haSmall u hum hu0 hmass.1 hmass.2
  have hGB:G⊆ball (0:E₃) (2*R):=hG.2.1.trans
    ((cornerRadialThinCylinder_subset haR).trans (ball_subset_ball (by linarith)))
  have hgood:∀z∈G,δ₀≤h false z:=by
    intro z hz
    change z∈K∧u z≤L/2 at hz
    change L/(2*D)≤(L+2*η-u z)/D
    rw [show L/(2*D)=(L/2)/D from by field_simp [hD.ne'] <;> ring]
    apply (div_le_div_iff_of_pos_right hD).mpr
    linarith [hz.2]
  have HH:=Hharnack A h hlocal hswitch G hG.1 hGB hG.2.2 hgood
  have hsmall: b≤(L+2*η-(logCornerB (S n) (T n) left north r0 (t n,θ n))^2)/D:=by
    by_cases hm:θ n≤Real.pi/4
    · have H:=HH false (θ n) ⟨hθ.1,hm⟩
      change b≤(L+2*η-cornerEdgeTwistSquare3 (S n) (T n) left north false r0 (t n)
        (cornerRadialMeridian (θ n) 0))/D at H
      rw [cornerEdgeTwistSquare3_apply,cornerRadialMeridian_radialNorm,abs_of_nonneg hθ.1] at H
      rw [show cornerRadialMeridian (θ n) 0 2=0 from rfl] at H
      simpa [cornerNormalOffset,cornerNormalSign] using H
    · let q:=Real.pi/2-θ n
      have hq:q∈Icc 0 (Real.pi/4):=⟨sub_nonneg.mpr hθ.2,by dsimp [q];linarith⟩
      have H:=HH true q hq
      change b≤(L+2*η-cornerEdgeTwistSquare3 (S n) (T n) left north true r0 (t n)
        (cornerRadialMeridian q 0))/D at H
      rw [cornerEdgeTwistSquare3_apply,cornerRadialMeridian_radialNorm,abs_of_nonneg hq.1] at H
      have he:Real.pi/2 + (-1:ℝ)*q=θ n:=by dsimp [q];ring
      rw [show cornerRadialMeridian q 0 2=0 from rfl] at H
      simp only [cornerNormalOffset,cornerNormalSign,ite_true,add_zero,he] at H
      exact H
  have Hlt:(L+2*η-(logCornerB (S n) (T n) left north r0 (t n,θ n))^2)/D<3*η/D:=
    (div_lt_div_iff_of_pos_right hD).mpr (by linarith [hlow n])
  exact (not_lt_of_ge hsmall) (Hlt.trans hnb)

theorem nativeCorner_twist_uniform_decay {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool)
    {ε:ℝ}(hε:0<ε):
    ∃tmin≥2,∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax→
      ∀θ∈Icc 0 (Real.pi/2),|logCornerB S T left north r0 (t,θ)|≤ε:=by
  obtain ⟨tmin,htmin,H⟩:=nativeCorner_twist_square_uniform_decay hΛ hr hry hrδ hδ hδπ hB hd hMmax
    left north (ε:=ε^2) (by positivity)
  refine ⟨tmin,htmin,?_⟩
  intro S T t ht hS hrx hb hM θ hθ
  apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  exact H S T t ht hS hrx hb hM θ hθ

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
