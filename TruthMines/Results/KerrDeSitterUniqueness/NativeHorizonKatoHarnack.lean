/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonNewtonLocalMean4
import Mathlib.Tactic

/-! Genuine positive Harnack estimate with a small local Newton mass.
The proof is the weighted-distance maximum and actual ball-mean
absorption argument. The constant 512 reflects dimension four, and no
conditional Green kernel or regularity of the potential is assumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff Laplacian

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem positive_newton_upper4 {R:ℝ}(hR:0<R)(c:E₄)(u V:E₄→ℝ)
    (hu:ContDiffOn ℝ ∞ u (ball c (3*R)))
    (hp:∀x∈ball c (3*R),0<u x ∧ 0≤V x ∧ Δ u x=-(V x*u x))
    (hK:∀x∈ball c (2*R),∀ r : ℝ, 0 < r → r ≤ R →
      IntegrableOn (fun y=>(‖x-y‖^2)⁻¹*V y) (ball x r) ∧
      (∫ y in ball x r,(‖x-y‖^2)⁻¹*V y)≤surfaceMass4/16):
    ∀x∈closedBall c R,u x≤512*u c:=by
  let D:=fun x:E₄=>2*R-dist x c
  let G:=fun x:E₄=>(D x)^4*u x
  let L:=∫ x in ball c (2*R),u x
  have sub23:closedBall c (2*R)⊆ball c (3*R):=closedBall_subset_ball (by linarith)
  have Gc:ContinuousOn G (closedBall c (2*R)):=
    ((continuous_const.sub (continuous_id.dist continuous_const)).pow 4).continuousOn.mul
      (hu.continuousOn.mono sub23)
  obtain ⟨p,hp2,hmax⟩:=(isCompact_closedBall c (2*R)).exists_isMaxOn
    ⟨c,mem_closedBall_self (by positivity)⟩ Gc
  have hcp:c∈ball c (3*R):=mem_ball_self (by positivity)
  have hpG:0<G p:=by
    have H:=hmax (mem_closedBall_self (by positivity : 0≤2*R))
    have hc:0<G c:=by unfold G D;rw [dist_self,sub_zero];exact mul_pos (by positivity) (hp c hcp).1
    exact hc.trans_le H
  let d:=D p
  have hd0:0≤d:=sub_nonneg.mpr (mem_closedBall.mp hp2)
  have hd:0<d:=by
    by_contra! H
    have E:d=0:=le_antisymm H hd0
    change 0<d^4*u p at hpG
    simp [E] at hpG
  have hpInterior:p∈ball c (2*R):=mem_ball.mpr (sub_pos.mp hd)
  have hup:0<u p:=(hp p (ball_subset_ball (by linarith) hpInterior)).1
  let r:=d/2
  have hr:0<r:=by unfold r;positivity
  have hrD:r<d:=by unfold r;linarith
  have hrR:r≤R:=by unfold r d D;linarith [dist_nonneg (x:=p) (y:=c)]
  have hsubD:ball p d⊆ball c (2*R):=by
    intro y hy
    rw [mem_ball] at *
    change dist y p<2*R-dist p c at hy
    linarith [dist_triangle y p c]
  have hsub:ball p r⊆ball c (2*R):=(ball_subset_ball hrD.le).trans hsubD
  have hsub3:ball p d⊆ball c (3*R):=hsubD.trans (ball_subset_ball (by linarith))
  have hloc:∀y∈ball p r,u y≤16*u p:=by
    intro y hy
    have hyD:d/2≤D y:=by
      have H:=mem_ball.mp hy
      unfold r d D at *
      linarith [dist_triangle y p c]
    have hypos:0<u y:=(hp y (hsub3 (ball_subset_ball hrD.le hy))).1
    have H:(d/2)^4*u y≤G y:=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hyD _) hypos.le
    have H':(d/2)^4*u y≤d^4*u p:=H.trans (hmax (ball_subset_closedBall (hsub hy)))
    have E:d^4*u y≤d^4*(16*u p):=by nlinarith only [H']
    exact le_of_mul_le_mul_left E (pow_pos hd _)
  have hs:=hK p hpInterior r hr hrR
  have Hmean:=positive_newton_mean_bound4 hr hrD (show 0≤16*u p by positivity)
    (hu.mono hsub3) (fun y hy=>⟨(hp y (hsub3 (ball_subset_ball hrD.le hy))).1.le,
      (hp y (hsub3 (ball_subset_ball hrD.le hy))).2⟩) hloc hs.1
  have hmean:(∫ y in ball p r,u y)≤L:=by
    apply setIntegral_mono_set
      ((hu.continuousOn.mono sub23).integrableOn_compact (isCompact_closedBall c (2*R)) |>.mono_set ball_subset_closedBall)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact (hp y (ball_subset_ball (by linarith) hy)).1.le
    · exact Eventually.of_forall hsub
  have hm:=surfaceMass4_pos
  have hsrc:(16*u p)/(2*surfaceMass4)*(∫ y in ball p r,(‖p-y‖^2)⁻¹*V y)≤u p/2:=by
    calc _≤(16*u p)/(2*surfaceMass4)*(surfaceMass4/16):=
          mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _=_:=by field_simp [hm.ne'];ring
  have H:u p≤4/(surfaceMass4*r^4)*L+u p/2:=
    Hmean.trans (add_le_add (mul_le_mul_of_nonneg_left hmean (by positivity)) hsrc)
  have Hhalf:u p/2≤4/(surfaceMass4*r^4)*L:=by linarith
  have Hscale:=mul_le_mul_of_nonneg_left Hhalf (show 0≤2*d^4 by positivity)
  have E1:2*d^4*(u p/2)=d^4*u p:=by ring
  have E2:2*d^4*(4/(surfaceMass4*r^4)*L)=128/surfaceMass4*L:=by
    unfold r
    field_simp [hm.ne',hd.ne']
    ring
  rw [E1,E2] at Hscale
  have HL:=superharmonic_ball_mean4 (z:=c) (r:=2*R) (R:=3*R) (by positivity) (by linarith) hu
    (fun y hy=>by
      have hy':y∈ball c (3*R):=ball_subset_ball (by linarith) hy
      rw [(hp y hy').2.2]
      exact neg_nonpos.mpr (mul_nonneg (hp y hy').2.1 (hp y hy').1.le))
  change L≤surfaceMass4*(2*R)^4/4*u c at HL
  have U:128/surfaceMass4*L≤R^4*(512*u c):=by
    calc _≤128/surfaceMass4*(surfaceMass4*(2*R)^4/4*u c):=
          mul_le_mul_of_nonneg_left HL (by positivity)
      _=_:=by field_simp [hm.ne'];ring
  intro x hx
  have hx2:x∈closedBall c (2*R):=closedBall_subset_closedBall (by linarith) hx
  have hxD:R≤D x:=by unfold D;linarith [mem_closedBall.mp hx]
  have hxpos:0<u x:=(hp x (sub23 hx2)).1
  have Hx:R^4*u x≤G x:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hxD _) hxpos.le
  exact le_of_mul_le_mul_left ((Hx.trans (hmax hx2)).trans (Hscale.trans U)) (pow_pos hR _)

/-- Genuine positive Kato-small Harnack estimate on an open four-ball.
The only smallness input is the actual ordinary Newton integral on
balls about all relevant centers. -/
theorem positive_horizon_newton_harnack {R:ℝ}(hR:0<R)(c:E₄)(u V:E₄→ℝ)
    (hu:ContDiffOn ℝ ∞ u (ball c (4*R)))
    (hp:∀x∈ball c (4*R),0<u x ∧ 0≤V x ∧ Δ u x=-(V x*u x))
    (hK:∀x∈ball c (3*R),∀ r : ℝ, 0 < r → r ≤ R →
      IntegrableOn (fun y=>(‖x-y‖^2)⁻¹*V y) (ball x r) ∧
      (∫ y in ball x r,(‖x-y‖^2)⁻¹*V y)≤surfaceMass4/16):
    ∀x∈closedBall c R,u c/512≤u x ∧ u x≤512*u c:=by
  have sub34:ball c (3*R)⊆ball c (4*R):=ball_subset_ball (by linarith)
  have sub23:ball c (2*R)⊆ball c (3*R):=ball_subset_ball (by linarith)
  have U:=positive_newton_upper4 hR c u V (hu.mono sub34)
    (fun y hy=>hp y (sub34 hy)) (fun y hy r hr hrR=>hK y (sub23 hy) r hr hrR)
  intro x hx
  have subx3:ball x (3*R)⊆ball c (4*R):=by
    intro y hy
    rw [mem_ball] at *
    linarith [dist_triangle y x c,mem_closedBall.mp hx]
  have subx2:ball x (2*R)⊆ball c (3*R):=by
    intro y hy
    rw [mem_ball] at *
    linarith [dist_triangle y x c,mem_closedBall.mp hx]
  have Ux:=positive_newton_upper4 hR x u V (hu.mono subx3)
    (fun y hy=>hp y (subx3 hy)) (fun y hy r hr hrR=>hK y (subx2 hy) r hr hrR)
  have hc:c∈closedBall x R:=by rw [mem_closedBall,dist_comm];exact mem_closedBall.mp hx
  exact ⟨(div_le_iff₀ (by norm_num : (0:ℝ)<512)).2 (by simpa [mul_comm] using Ux c hc),U x hx⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
