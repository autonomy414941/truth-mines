/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanNewtonMean
import Mathlib.Tactic

/-! # Actual small-Newton-mass Harnack in dimension at least three

The weighted-distance maximum proof is the same classical proof as in
the existing four-dimensional result. Here the dimension and the
smallness threshold are explicit, for use in the higher radial lifts.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal RealInnerProductSpace Laplacian

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- Newton mass threshold at which the weighted-distance maximum
absorption loses at most half the positive center value. -/
def euclideanNewtonSmallness (p:ℕ):ℝ:=
  euclideanSurfaceMass (p+2)*p/(2*(2:ℝ)^(p+2))

def euclideanNewtonHarnackConstant (p:ℕ):ℝ:=
  2*((2:ℝ)^(p+2))^2

theorem euclideanNewtonHarnackConstant_pos (p:ℕ):
    0<euclideanNewtonHarnackConstant p:=by unfold euclideanNewtonHarnackConstant;positivity

private theorem positive_euclidean_newton_upper {p:ℕ}(hp:0<p){R:ℝ}(hR:0<R)
    (c:Euclidean (p+2))(u V:Euclidean (p+2)→ℝ)
    (hu:ContDiffOn ℝ ∞ u (ball c (3*R)))
    (hpos:∀x∈ball c (3*R),0<u x ∧ 0≤V x ∧ Δ u x=-(V x*u x))
    (hK:∀x∈ball c (2*R),∀ r : ℝ, 0 < r → r ≤ R →
      IntegrableOn (fun y=>(‖x-y‖^p)⁻¹*V y) (ball x r) ∧
      (∫ y in ball x r,(‖x-y‖^p)⁻¹*V y)≤euclideanNewtonSmallness p):
    ∀x∈closedBall c R,u x≤euclideanNewtonHarnackConstant p*u c:=by
  let n:=p+2
  let S:=euclideanSurfaceMass n
  let B:ℝ:=2^n
  have hB:0<B:=by dsimp[B];positivity
  have hS:0<S:=euclideanSurfaceMass_pos (by dsimp[n];omega)
  have hn:0<(n:ℝ):=by dsimp[n];positivity
  have hpR:0<(p:ℝ):=by exact_mod_cast hp
  let D:=fun x:Euclidean n=>2*R-dist x c
  let G:=fun x:Euclidean n=>(D x)^n*u x
  let L:=∫ x in ball c (2*R),u x
  have sub23:closedBall c (2*R)⊆ball c (3*R):=closedBall_subset_ball (by linarith)
  have Gc:ContinuousOn G (closedBall c (2*R)):=
    ((continuous_const.sub (continuous_id.dist continuous_const)).pow n).continuousOn.mul
      (hu.continuousOn.mono sub23)
  obtain ⟨z,hz2,hmax⟩:=(isCompact_closedBall c (2*R)).exists_isMaxOn
    ⟨c,mem_closedBall_self (by positivity)⟩ Gc
  have hcp:c∈ball c (3*R):=mem_ball_self (by positivity)
  have hzG:0<G z:=by
    have H:=hmax (mem_closedBall_self (by positivity : 0≤2*R))
    have hc:0<G c:=by unfold G D;rw [dist_self,sub_zero];exact mul_pos (by positivity) (hpos c hcp).1
    exact hc.trans_le H
  let d:=D z
  have hd0:0≤d:=sub_nonneg.mpr (mem_closedBall.mp hz2)
  have hd:0<d:=by
    by_contra! H
    have E:d=0:=le_antisymm H hd0
    change 0<d^n*u z at hzG
    have hn0:n≠0:=by dsimp[n];omega
    simp [E,hn0] at hzG
  have hzInterior:z∈ball c (2*R):=mem_ball.mpr (sub_pos.mp hd)
  have huz:0<u z:=(hpos z (ball_subset_ball (by linarith) hzInterior)).1
  let r:=d/2
  have hr:0<r:=by unfold r;positivity
  have hrD:r<d:=by unfold r;linarith
  have hrR:r≤R:=by unfold r d D;linarith [dist_nonneg (x:=z) (y:=c)]
  have hsubD:ball z d⊆ball c (2*R):=by
    intro y hy
    rw [mem_ball] at *
    change dist y z<2*R-dist z c at hy
    linarith [dist_triangle y z c]
  have hsub:ball z r⊆ball c (2*R):=(ball_subset_ball hrD.le).trans hsubD
  have hsub3:ball z d⊆ball c (3*R):=hsubD.trans (ball_subset_ball (by linarith))
  have hloc:∀y∈ball z r,u y≤B*u z:=by
    intro y hy
    have hyD:d/2≤D y:=by
      have H:=mem_ball.mp hy
      unfold r d D at *
      linarith [dist_triangle y z c]
    have hypos:0<u y:=(hpos y (hsub3 (ball_subset_ball hrD.le hy))).1
    have H:(d/2)^n*u y≤G y:=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hyD _) hypos.le
    have H':(d/2)^n*u y≤d^n*u z:=H.trans (hmax (ball_subset_closedBall (hsub hy)))
    rw [div_pow,show (2:ℝ)^n=B from rfl,div_mul_eq_mul_div] at H'
    have E: d^n*u y≤d^n*(B*u z):=by
      have H'' := (div_le_iff₀ hB).1 H'
      convert H'' using 1; ring
    exact le_of_mul_le_mul_left E (pow_pos hd _)
  have hs:=hK z hzInterior r hr hrR
  have Hmean:=positive_euclidean_newton_ball_lower hp hr hrD (show 0≤B*u z by positivity)
    (hu.mono hsub3) (fun y hy=>⟨(hpos y (hsub3 (ball_subset_ball hrD.le hy))).1.le,
      (hpos y (hsub3 (ball_subset_ball hrD.le hy))).2⟩) hloc hs.1
  have hmean:(∫ y in ball z r,u y)≤L:=by
    apply setIntegral_mono_set
      ((hu.continuousOn.mono sub23).integrableOn_compact (isCompact_closedBall c (2*R)) |>.mono_set ball_subset_closedBall)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact (hpos y (ball_subset_ball (by linarith) hy)).1.le
    · exact Eventually.of_forall hsub
  have hsrc:(B*u z)/(p:ℝ)*(∫ y in ball z r,(‖z-y‖^p)⁻¹*V y)≤S*u z/2:=by
    calc _≤(B*u z)/(p:ℝ)*euclideanNewtonSmallness p:=
          mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _=_:=by
        change B*u z/(p:ℝ)*(S*p/(2*B))=S*u z/2
        field_simp
  change (S*u z-(B*u z)/(p:ℝ)*(∫ y in ball z r,(‖z-y‖^p)⁻¹*V y))*r^n/(n:ℝ)≤_ at Hmean
  have Hhalf:(S*u z/2)*r^n/(n:ℝ)≤L:=by
    apply le_trans _ (Hmean.trans hmean)
    apply div_le_div_of_nonneg_right _ hn.le
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
    linarith
  have Hscale:=mul_le_mul_of_nonneg_left Hhalf (show 0≤2*B*n by positivity)
  have E1:2*B*n*((S*u z/2)*r^n/(n:ℝ))=S*d^n*u z:=by
    unfold r B
    rw [div_pow]
    field_simp
  rw [E1] at Hscale
  have HL:=euclidean_superharmonic_ball_mean hp (c:=c) (r:=2*R) (R:=3*R) (by positivity) (by linarith) hu
    (fun y hy=>by
      have hy':y∈ball c (3*R):=ball_subset_ball (by linarith) hy
      rw [(hpos y hy').2.2]
      exact neg_nonpos.mpr (mul_nonneg (hpos y hy').2.1 (hpos y hy').1.le))
  change L≤S*(2*R)^n/(n:ℝ)*u c at HL
  have U:2*B*n*L≤S*R^n*(euclideanNewtonHarnackConstant p*u c):=by
    calc _≤2*B*n*(S*(2*R)^n/(n:ℝ)*u c):=
          mul_le_mul_of_nonneg_left HL (by positivity)
      _=_:=by
        rw [mul_pow,show (2:ℝ)^n=B from rfl]
        change 2*B*n*(S*(B*R^n)/(n:ℝ)*u c)=S*R^n*(2*B^2*u c)
        field_simp
  intro x hx
  have hx2:x∈closedBall c (2*R):=closedBall_subset_closedBall (by linarith) hx
  have hxD:R≤D x:=by unfold D;linarith [mem_closedBall.mp hx]
  have hxpos:0<u x:=(hpos x (sub23 hx2)).1
  have Hx:R^n*u x≤G x:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hxD _) hxpos.le
  have Hx':S*(R^n*u x)≤S*G z:=mul_le_mul_of_nonneg_left (Hx.trans (hmax hx2)) hS.le
  have Hx'':S*(R^n*u x)≤S*R^n*(euclideanNewtonHarnackConstant p*u c):=by
    apply Hx'.trans
    change S*(d^n*u z)≤_
    exact (by simpa only [mul_assoc] using Hscale.trans U)
  exact le_of_mul_le_mul_left (show (S*R^n)*u x≤(S*R^n)*(euclideanNewtonHarnackConstant p*u c) from by
    simpa only [mul_assoc] using Hx'') (mul_pos hS (pow_pos hR n))

/-- Positive Harnack comparison for every dimension p+2 >= 3, with the
actual local Newton source integrals as the only smallness input. -/
theorem positive_euclidean_newton_harnack {p:ℕ}(hp:0<p){R:ℝ}(hR:0<R)
    (c:Euclidean (p+2))(u V:Euclidean (p+2)→ℝ)
    (hu:ContDiffOn ℝ ∞ u (ball c (4*R)))
    (hpos:∀x∈ball c (4*R),0<u x ∧ 0≤V x ∧ Δ u x=-(V x*u x))
    (hK:∀x∈ball c (3*R),∀ r : ℝ, 0 < r → r ≤ R →
      IntegrableOn (fun y=>(‖x-y‖^p)⁻¹*V y) (ball x r) ∧
      (∫ y in ball x r,(‖x-y‖^p)⁻¹*V y)≤euclideanNewtonSmallness p):
    ∀x∈closedBall c R,
      u c/euclideanNewtonHarnackConstant p≤u x ∧ u x≤euclideanNewtonHarnackConstant p*u c:=by
  have sub34:ball c (3*R)⊆ball c (4*R):=ball_subset_ball (by linarith)
  have sub23:ball c (2*R)⊆ball c (3*R):=ball_subset_ball (by linarith)
  have U:=positive_euclidean_newton_upper hp hR c u V (hu.mono sub34)
    (fun y hy=>hpos y (sub34 hy)) (fun y hy r hr hrR=>hK y (sub23 hy) r hr hrR)
  intro x hx
  have subx3:ball x (3*R)⊆ball c (4*R):=by
    intro y hy
    rw [mem_ball] at *
    linarith [dist_triangle y x c,mem_closedBall.mp hx]
  have subx2:ball x (2*R)⊆ball c (3*R):=by
    intro y hy
    rw [mem_ball] at *
    linarith [dist_triangle y x c,mem_closedBall.mp hx]
  have Ux:=positive_euclidean_newton_upper hp hR x u V (hu.mono subx3)
    (fun y hy=>hpos y (subx3 hy)) (fun y hy r hr hrR=>hK y (subx2 hy) r hr hrR)
  have hc:c∈closedBall x R:=by rw [mem_closedBall,dist_comm];exact mem_closedBall.mp hx
  exact ⟨(div_le_iff₀ (euclideanNewtonHarnackConstant_pos p)).2 (by simpa [mul_comm] using Ux c hc),U x hx⟩

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
