/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPositivePotentialMean
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Interior Harnack and logarithmic gradient bound for positive solutions

A common small radius for the bounded potential gives a center-relative
supremum on the half-disk. The signed Poisson gradient estimate bounds
the gradient at the center by a multiple of its value. Applying the same
estimate at every point of an interior disk and integrating the actual
logarithmic differential along a straight segment gives two-sided
Harnack control. All constants are independent of the solution.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem laplacian_fourth_le {u : Plane→ℝ} {c : Plane} {s R A : ℝ}
    (hs : 0<s) (hsR : s<R) (hA : 0≤A) (hu : ContDiffOn ℝ ∞ u (ball c R))
    (hb : ∀ x∈ball c s, |Laplacian.laplacian u x|≤A) :
    diskFourthNorm (Laplacian.laplacian u) c s ≤
      ((surfaceMass/2)*s^2)^(1/4:ℝ)*A := by
  have hmass := surfaceMass_pos
  obtain ⟨v,hv,_,hlap⟩ := exists_smooth_disk_extension hs hsR hu
  have hcont := laplacian_continuous hv
  have hI : (∫ x in ball c s, |Laplacian.laplacian u x|^(4:ℝ)) =
      ∫ x in ball c s, |Laplacian.laplacian v x|^(4:ℝ) :=
    setIntegral_congr_fun measurableSet_ball (fun x hx=>by rw [hlap hx])
  have hbound : (∫ x in ball c s, |Laplacian.laplacian v x|^(4:ℝ))≤
      ((surfaceMass/2)*s^2)*A^(4:ℝ) := by
    calc
      _ ≤ ∫ x in ball c s, A^(4:ℝ) :=
        setIntegral_mono_on
          (continuous_integrableOn_ball (hcont.abs.rpow_const (fun _=>Or.inr (by norm_num))) c s)
          (integrableOn_const (by finiteness)) measurableSet_ball (fun x hx=>by
            rw [hlap hx]; exact Real.rpow_le_rpow (abs_nonneg _) (hb x hx) (by norm_num))
      _ = _ := by rw [setIntegral_const,diskVolume_real c hs.le,smul_eq_mul]
  unfold diskFourthNorm
  rw [hI]
  refine (Real.rpow_le_rpow
    (setIntegral_nonneg measurableSet_ball (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _))
    hbound (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hA _),← Real.rpow_mul hA]
  norm_num

/-- Uniform bound of the actual derivative relative to the positive
center value, on a disk where the bounded potential is small in L². -/
theorem positive_potential_fderiv_center {u V : Plane→ℝ} {c : Plane} {r R M : ℝ}
    (hr : 0<r) (hrR : r<R) (hr1 : r≤1) (hscale : 8*r*M≤1)
    (hM : 0≤M) (hu : ContDiffOn ℝ ∞ u (ball c R)) (hV : ContDiffOn ℝ ∞ V (ball c R))
    (h : ∀ x∈ball c r, 0<u x ∧ 0≤V x ∧ V x≤M ∧
      Laplacian.laplacian u x=-(V x*u x)) :
    ‖fderiv ℝ u c‖≤
      2*((surfaceMass*32/(r/2)+2*Real.sqrt (r/2)*(surfaceMass/2)^(3/4:ℝ)*
        ((surfaceMass/2)*(r/2)^2)^(1/4:ℝ)*(M*32))/(surfaceMass/2))*u c := by
  have hmass := surfaceMass_pos
  have hc := (h c (mem_ball_self hr)).1
  have hsmall := bounded_potential_smallness hr hrR hr1 hscale hM hV
    (fun x hx=>by rw [abs_of_nonneg (h x hx).2.1]; exact (h x hx).2.2.1)
  have hb := positive_potential_inner_bound hr hrR hu hV
    (fun x hx=>⟨(h x hx).1,(h x hx).2.1⟩) (fun x hx=>(h x hx).2.2.2) hsmall
  let s := r/2
  have hs : 0<s := by dsimp [s]; positivity
  have hsR : s<R := by dsimp [s]; linarith
  have hsource : ∀ x∈ball c s, |Laplacian.laplacian u x|≤ M*32*u c := by
    intro x hx
    have hx' : x∈ball c r := ball_subset_ball (by dsimp [s]; linarith) hx
    rcases h x hx' with ⟨hpx,hVx,hVM,hEq⟩
    rw [hEq,abs_neg,abs_mul,abs_of_nonneg hVx]
    exact (mul_le_mul hVM (hb x (ball_subset_closedBall hx)) (abs_nonneg _) hM).trans_eq (by ring)
  have hd := laplacian_fourth_le hs hsR (show 0≤M*32*u c by positivity) hu hsource
  have hg := signed_poisson_fderiv_bound hs hsR hu hb
  calc
    ‖fderiv ℝ u c‖ ≤
        2*((surfaceMass*(32*u c)/s+2*Real.sqrt s*(surfaceMass/2)^(3/4:ℝ)*
          diskFourthNorm (Laplacian.laplacian u) c s)/(surfaceMass/2)) := hg
    _ ≤ 2*((surfaceMass*(32*u c)/s+2*Real.sqrt s*(surfaceMass/2)^(3/4:ℝ)*
          (((surfaceMass/2)*s^2)^(1/4:ℝ)*(M*32*u c)))/(surfaceMass/2)) := by
      gcongr
    _ = _ := by dsimp [s]; ring

/-- Harnack comparison and true first-derivative control on an interior
disk for a smooth positive solution of the signed planar equation
`-Δu=Vu` with uniformly bounded nonnegative potential. -/
theorem positive_potential_harnack_gradient {R M : ℝ} (hR : 0<R) (hM : 0≤M) :
    ∃ C≥1, ∀ (c : Plane) (u V : Plane→ℝ),
      ContDiffOn ℝ ∞ u (ball c (2*R))→ContDiffOn ℝ ∞ V (ball c (2*R))→
      (∀ x∈ball c (2*R), 0<u x ∧ 0≤V x ∧ V x≤M ∧
        Laplacian.laplacian u x=-(V x*u x))→
      ∀ x∈closedBall c R,
        u c/C≤u x ∧ u x≤C*u c ∧ ‖fderiv ℝ u x‖≤C*u c ∧
          ‖fderiv ℝ (fun z=>Real.log (u z)) x‖≤C := by
  let r := min (R/2) (min 1 (1/(8*(M+1))))
  have hr : 0<r := by dsimp [r]; positivity
  have hrR : r<R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr1 : r≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrsmall : r≤1/(8*(M+1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hscale : 8*r*M≤1 := by
    have h := (le_div_iff₀ (show 0<8*(M+1) by positivity)).1 hrsmall
    nlinarith
  have hmass := surfaceMass_pos
  let D := 2*((surfaceMass*32/(r/2)+2*Real.sqrt (r/2)*(surfaceMass/2)^(3/4:ℝ)*
      ((surfaceMass/2)*(r/2)^2)^(1/4:ℝ)*(M*32))/(surfaceMass/2))
  have hD : 0≤D := by dsimp [D]; positivity
  let K := Real.exp (D*R)
  have hK : 1≤K := by
    dsimp [K]
    exact Real.one_le_exp_iff.mpr (mul_nonneg hD hR.le)
  let C := (1+D)*K
  have hC : C≥1 := by
    change 1≤(1+D)*K
    nlinarith
  have hKC : K≤C := by dsimp [C]; nlinarith
  have hDC : D≤C := by dsimp [C]; nlinarith
  refine ⟨C,hC,?_⟩
  intro c u V hu hv hp
  have hc : 0<u c := (hp c (mem_ball_self (by positivity))).1
  have sub (x : Plane) (hx : x∈closedBall c R) : ball x R⊆ball c (2*R) := by
    intro z hz
    rw [mem_ball] at hz ⊢
    exact (dist_triangle z x c).trans_lt (by linarith [mem_closedBall.mp hx])
  have hin (x : Plane) (hx : x∈closedBall c R) : x∈ball c (2*R) :=
    sub x hx (mem_ball_self hR)
  have hrel (x : Plane) (hx : x∈closedBall c R) : ‖fderiv ℝ u x‖≤D*u x :=
    positive_potential_fderiv_center hr hrR hr1 hscale hM
      (hu.mono (sub x hx)) (hv.mono (sub x hx))
      (fun z hz=>hp z (sub x hx (ball_subset_ball hrR.le hz)))
  have hdiff (x : Plane) (hx : x∈closedBall c R) : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (isOpen_ball.mem_nhds (hin x hx))).differentiableAt (by simp)
  have hlog (x : Plane) (hx : x∈closedBall c R) :
      HasFDerivAt (fun z=>Real.log (u z)) ((u x)⁻¹ • fderiv ℝ u x) x :=
    (Real.hasDerivAt_log (hp x (hin x hx)).1.ne').comp_hasFDerivAt x (hdiff x hx).hasFDerivAt
  have hlogb (x : Plane) (hx : x∈closedBall c R) :
      ‖fderiv ℝ (fun z=>Real.log (u z)) x‖≤D := by
    have hxpos := (hp x (hin x hx)).1
    rw [(hlog x hx).fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hxpos)]
    calc
      _ ≤ (u x)⁻¹*(D*u x) := mul_le_mul_of_nonneg_left (hrel x hx) (inv_nonneg.mpr hxpos.le)
      _ = D := by field_simp [hxpos.ne']
  intro x hx
  have hxpos := (hp x (hin x hx)).1
  have hseg := (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(hlog z hz).differentiableAt) hlogb (mem_closedBall_self hR.le) hx
  rw [Real.norm_eq_abs] at hseg
  have hL : |Real.log (u x)-Real.log (u c)|≤D*R :=
    hseg.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using mem_closedBall.mp hx) hD)
  have hlow : Real.log (u c)≤Real.log (u x)+D*R := by linarith [(abs_le.mp hL).1]
  have hupp : Real.log (u x)≤Real.log (u c)+D*R := by linarith [(abs_le.mp hL).2]
  have h1 := Real.exp_le_exp.mpr hlow
  have h2 := Real.exp_le_exp.mpr hupp
  rw [Real.exp_log hc,Real.exp_add,Real.exp_log hxpos] at h1
  rw [Real.exp_log hxpos,Real.exp_add,Real.exp_log hc] at h2
  change u c ≤ u x*K at h1
  change u x ≤ u c*K at h2
  have hupper : u x≤K*u c := by simpa [mul_comm] using h2
  refine ⟨(div_le_iff₀ (show 0<C by linarith)).2
    (h1.trans (mul_le_mul_of_nonneg_left hKC hxpos.le)),
    hupper.trans (mul_le_mul_of_nonneg_right hKC hc.le),?_,(hlogb x hx).trans hDC⟩
  calc
    ‖fderiv ℝ u x‖ ≤ D*u x := hrel x hx
    _ ≤ D*(K*u c) := mul_le_mul_of_nonneg_left hupper hD
    _ ≤ C*u c := by
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hc.le
      dsimp [C]
      nlinarith

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
