/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonGradient
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Translation differences of planar Poisson solutions

The signed Poisson derivative estimate controls the first derivative
uniformly from a local supremum bound and a fourth-power source norm.
Apply the same estimate to actual translates minus the original
function. The supremum of this difference is bounded by the first
derivative times the translation length, and its fourth-power source
norm is at most twice the original local norm. Choosing the disk radius
first and the translation length second proves first-jet equicontinuity.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem diskFourthNorm_translate (f : Plane→ℝ) (c h : Plane) (r : ℝ) :
    diskFourthNorm (fun y=>f (y+h)) c r=diskFourthNorm f (c+h) r := by
  unfold diskFourthNorm
  congr 1
  rw [← integral_ball_translate (fun y=>|f (y+h)|^(4:ℝ)) c r]
  simp_rw [add_assoc]
  exact integral_ball_translate (fun y=>|f y|^(4:ℝ)) (c+h) r

private theorem continuous_memLp_disk {f : Plane→ℝ} (hf : Continuous f) (c : Plane) (r : ℝ) :
    MemLp f 4 (volume.restrict (ball c r)) := by
  let μ := (volume:Measure Plane).restrict (ball c r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C,hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure Plane)) measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx))

private theorem diskFourthNorm_sub_le {f g : Plane→ℝ} (hf : Continuous f) (hg : Continuous g)
    (c : Plane) (r : ℝ) :
    diskFourthNorm (f-g) c r≤diskFourthNorm f c r+diskFourthNorm g c r := by
  rw [diskFourthNorm_eq_lpNorm (hf.sub hg).aestronglyMeasurable,
    diskFourthNorm_eq_lpNorm hf.aestronglyMeasurable,diskFourthNorm_eq_lpNorm hg.aestronglyMeasurable]
  exact lpNorm_sub_le (continuous_memLp_disk hf c r) (by norm_num)

/-- Uniform genuine first derivative bound on the inner disk, from actual
supremum and fourth-power Laplacian bounds on the outer disk. -/
theorem bounded_poisson_fderiv_inner {R M N : ℝ} (hR : 0<R) (hM : 0≤M) (hN : 0≤N) :
    ∃ D≥0, ∀ (c : Plane) (u : Plane→ℝ), ContDiff ℝ ∞ u→
      (∀ x∈closedBall c (3*R), |u x|≤M)→
      diskFourthNorm (Laplacian.laplacian u) c (3*R)≤N→
      ∀ x∈closedBall c (2*R), ‖fderiv ℝ u x‖≤D := by
  have hmass := surfaceMass_pos
  let D := 2*((surfaceMass*M/R+2*Real.sqrt R*(surfaceMass/2)^(3/4:ℝ)*N)/(surfaceMass/2))
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro c u hu hsup hsource x hx
  have sub (y : Plane) (hy : y∈closedBall x R) : y∈closedBall c (3*R) := by
    rw [mem_closedBall] at hy hx ⊢
    linarith [dist_triangle y x c]
  have sub' : ball x R⊆ball c (3*R) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y x c,mem_closedBall.mp hx]
  have hb := signed_poisson_fderiv_bound hR (by linarith : R<2*R) hu.contDiffOn
    (fun y hy=>hsup y (sub y hy))
  have hn := (diskFourthNorm_mono_of_continuous (laplacian_continuous hu) sub').trans hsource
  have hcoeff : 0≤2*Real.sqrt R*(surfaceMass/2)^(3/4:ℝ) := by positivity
  exact hb.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hn hcoeff)) (by positivity)) (by norm_num))

/-- The actual translation-difference bound with a freely chosen interior
radius. The same estimate gives both the qualitative modulus and the
quantitative interior Hölder estimate. -/
theorem bounded_poisson_translation_derivative_bound {R N D r : ℝ}
    (_hR:0<R) (_hN:0≤N) (hD:0≤D) (hr:0<r) (hrR:r≤R/2)
    {c : Plane} {u:Plane→ℝ} (hu:ContDiff ℝ ∞ u)
    (hgrad:∀ y∈closedBall c (2*R), ‖fderiv ℝ u y‖≤D)
    (hn:diskFourthNorm (Laplacian.laplacian u) c (3*R)≤N)
    {x z:Plane} (hx:x∈closedBall c R) (hz:z∈closedBall c R) :
    dist (fderiv ℝ u x) (fderiv ℝ u z)≤
      (2*(surfaceMass/r)/(surfaceMass/2))*(D*dist x z)+
      (4*(surfaceMass/2)^(3/4:ℝ)/(surfaceMass/2))*Real.sqrt r*(2*N) := by
  have hmass := surfaceMass_pos
  let A := 2*(surfaceMass/r)/(surfaceMass/2)
  let B := 4*(surfaceMass/2)^(3/4:ℝ)/(surfaceMass/2)
  let δ := dist x z
  have hd' : ‖z-x‖≤δ := by simp [δ,dist_eq_norm,norm_sub_rev]
  have hlip (p q : Plane) (hp : p∈closedBall c (2*R)) (hq : q∈closedBall c (2*R)) :
      ‖u q-u p‖≤D*‖q-p‖ :=
    (convex_closedBall c (2*R)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _=>(hu.differentiable (by simp) p)) hgrad hp hq
  let h := z-x
  let w (y : Plane) := u (y+h)-u y
  have huT : ContDiff ℝ ∞ (fun p : Plane=>u (p+h)) := hu.comp (contDiff_id.add contDiff_const)
  have hw : ContDiff ℝ ∞ w := huT.sub hu
  have hshift (y : Plane) : dist (y+h) z=dist y x := by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    dsimp [h]
    abel
  have hb (y : Plane) (hy : y∈closedBall x r) : |w y|≤D*δ := by
    have hy₁ : y∈closedBall c (2*R) := by
      rw [mem_closedBall] at hy hx ⊢
      linarith [dist_triangle y x c]
    have hy₂ : y+h∈closedBall c (2*R) := by
      rw [mem_closedBall] at hy hz ⊢
      linarith [dist_triangle (y+h) z c,hshift y]
    have H := hlip y (y+h) hy₁ hy₂
    simpa only [Real.norm_eq_abs,w,add_sub_cancel_left] using
      H.trans (mul_le_mul_of_nonneg_left (show ‖y+h-y‖≤δ by simpa [h] using hd') hD)
  have hf := laplacian_continuous hu
  have hfT : Continuous (fun p : Plane=>Laplacian.laplacian u (p+h)) := hf.comp (continuous_id.add continuous_const)
  have hlap : Laplacian.laplacian w=(fun y=>Laplacian.laplacian u (y+h))-Laplacian.laplacian u := by
    funext y
    change Laplacian.laplacian ((fun p=>u (p+h))-u) y=_
    have h₁ : ContDiffAt ℝ 2 (fun p : Plane=>u (p+h)) y := huT.contDiffAt.of_le (by simp)
    have h₂ : ContDiffAt ℝ 2 u y := hu.contDiffAt.of_le (by simp)
    rw [h₁.laplacian_sub h₂,laplacian_translate]
    rfl
  have hsub (a : Plane) (ha : a∈closedBall c R) : ball a r⊆ball c (3*R) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y a c,mem_closedBall.mp ha]
  have hsrc : diskFourthNorm (Laplacian.laplacian w) x r≤2*N := by
    rw [hlap]
    refine (diskFourthNorm_sub_le hfT hf x r).trans ?_
    rw [diskFourthNorm_translate,show x+h=z by dsimp [h]; abel]
    exact (add_le_add ((diskFourthNorm_mono_of_continuous hf (hsub z hz)).trans hn)
      ((diskFourthNorm_mono_of_continuous hf (hsub x hx)).trans hn)).trans_eq (by ring)
  have H := signed_poisson_fderiv_bound hr (by linarith : r<R) hw.contDiffOn hb
  have hg : ‖fderiv ℝ w x‖≤A*(D*δ)+B*Real.sqrt r*(2*N) := by
    refine H.trans ?_
    have hp : 0≤2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left hsrc hp)) (by positivity)) (by norm_num)).trans_eq ?_
    dsimp [A,B]
    ring
  have heq : fderiv ℝ w x=fderiv ℝ u z-fderiv ℝ u x := by
    unfold w
    rw [show (fun y=>u (y+h)-u y)=(fun y=>u (y+h))-u from rfl,
      fderiv_sub (huT.differentiable (by simp) x)
        (hu.differentiable (by simp) x),
      fderiv_comp_add_right,show x+h=z by dsimp [h]; abel]
  rw [dist_eq_norm,norm_sub_rev,←heq]
  exact hg

/-- A common modulus of continuity for the actual value and derivative
on a closed inner disk, without convergence or sign hypotheses on Δu. -/
theorem bounded_poisson_firstjet_uniform_modulus {R M N : ℝ}
    (hR : 0<R) (hM : 0≤M) (hN : 0≤N) :
    ∀ ε>0, ∃ δ>0, ∀ (c : Plane) (u : Plane→ℝ), ContDiff ℝ ∞ u→
      (∀ x∈closedBall c (3*R), |u x|≤M)→
      diskFourthNorm (Laplacian.laplacian u) c (3*R)≤N→
      ∀ x z : Plane, x∈closedBall c R→z∈closedBall c R→dist x z<δ→
        dist (u x) (u z)<ε ∧ dist (fderiv ℝ u x) (fderiv ℝ u z)<ε := by
  obtain ⟨D,hD,hDb⟩ := bounded_poisson_fderiv_inner hR hM hN
  have hmass := surfaceMass_pos
  intro ε he
  let B := 4*(surfaceMass/2)^(3/4:ℝ)/(surfaceMass/2)
  have hB : 0≤B := by dsimp [B]; positivity
  let t := ε/(4*(B*(2*N)+1))
  have ht : 0<t := by dsimp [t]; positivity
  let r := min (R/2) (t^2)
  have hr : 0<r := by dsimp [r]; positivity
  have hrR : r≤R/2 := min_le_left _ _
  have hrt : Real.sqrt r≤t := (Real.sqrt_le_sqrt (min_le_right (R/2) (t^2))).trans_eq
    (Real.sqrt_sq ht.le)
  have hsmall : B*Real.sqrt r*(2*N)<ε/2 := by
    calc
      _ ≤ B*t*(2*N) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt hB) (by positivity)
      _ < ε/2 := by
        dsimp [t]
        rw [show B*(ε/(4*(B*(2*N)+1)))*(2*N)=
          (B*(2*N)*ε)/(4*(B*(2*N)+1)) by ring]
        apply (div_lt_iff₀ (by positivity : 0<4*(B*(2*N)+1))).2
        nlinarith [mul_nonneg he.le (mul_nonneg hB (show 0≤2*N by positivity))]
  let A := 2*(surfaceMass/r)/(surfaceMass/2)
  have hA : 0≤A := by dsimp [A]; positivity
  let δ := ε/(2*(D+A*D+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hd₁ : D*δ<ε/2 := by
    dsimp [δ]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0<2*(D+A*D+1))).2
    nlinarith [mul_nonneg he.le (mul_nonneg hA hD)]
  have hd₂ : A*D*δ<ε/2 := by
    dsimp [δ]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0<2*(D+A*D+1))).2
    nlinarith [mul_nonneg he.le hD]
  refine ⟨δ,hδ,?_⟩
  intro c u hu hsup hn x z hx hz hd
  have hd' : ‖z-x‖≤δ := by simpa [dist_eq_norm,norm_sub_rev] using hd.le
  have hgrad := hDb c u hu hsup hn
  have hlip (p q : Plane) (hp : p∈closedBall c (2*R)) (hq : q∈closedBall c (2*R)) :
      ‖u q-u p‖≤D*‖q-p‖ :=
    (convex_closedBall c (2*R)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _=>(hu.differentiable (by simp) p)) hgrad hp hq
  have hx' := closedBall_subset_closedBall (show R≤2*R by linarith) hx
  have hz' := closedBall_subset_closedBall (show R≤2*R by linarith) hz
  constructor
  · rw [dist_eq_norm,norm_sub_rev]
    exact ((hlip x z hx' hz').trans (mul_le_mul_of_nonneg_left hd' hD)).trans_lt (by linarith)
  have H := bounded_poisson_translation_derivative_bound hR hN hD hr hrR hu hgrad hn hx hz
  change dist (fderiv ℝ u x) (fderiv ℝ u z)≤A*(D*dist x z)+B*Real.sqrt r*(2*N) at H
  have hle : A*(D*dist x z)≤A*D*δ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd.le hD) hA
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
