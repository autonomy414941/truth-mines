/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact flat-domain hyperbolic frame Bochner formula

The scalar directional equations are the two orthonormal target-frame
components of a harmonic map into the curvature-minus-one half-plane.
We differentiate the genuine scalar equations and obtain the exact
sum of the target-covariant Hessian squares and curvature squares.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem laplacian_eq_planar_partials {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u) (x : Plane) :
    Laplacian.laplacian u x=∑ i : Fin 2,partialDeriv i (partialDeriv i u) x := by
  rw [← divergence_planarGradient hu x,
    coordDiv_eq_sum_partial ((planarGradient_smooth hu).differentiable (by simp) x)]
  rfl

theorem planar_laplacian_add {f g : Plane→ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Plane) :
    Laplacian.laplacian (fun y=>f y+g y) x=Laplacian.laplacian f x+Laplacian.laplacian g x := by
  exact ((hf.of_le (by simp)).contDiffAt).laplacian_add
    ((hg.of_le (by simp)).contDiffAt)

theorem planar_laplacian_const_mul {f : Plane→ℝ} (hf : ContDiff ℝ ∞ f)
    (c : ℝ) (x : Plane) :
    Laplacian.laplacian (fun y=>c*f y) x=c*Laplacian.laplacian f x := by
  exact InnerProductSpace.laplacian_smul c ((hf.of_le (by simp)).contDiffAt)

theorem planar_laplacian_sq {f : Plane→ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    Laplacian.laplacian (fun y=>f y^2) x=
      2*(∑ i : Fin 2,(partialDeriv i f x)^2)+2*f x*Laplacian.laplacian f x := by
  rw [laplacian_eq_planar_partials (hf.pow 2),laplacian_eq_planar_partials hf]
  have h (i : Fin 2) : partialDeriv i (fun y=>f y^2)=fun y=>2*f y*partialDeriv i f y := by
    funext y
    exact partialDeriv_sq (hf.differentiable (by simp) y)
  have hh (i : Fin 2) : partialDeriv i (partialDeriv i (fun y=>f y^2)) x=
      2*(partialDeriv i f x)^2+2*f x*partialDeriv i (partialDeriv i f) x := by
    rw [h,partialDeriv_mul ((contDiff_const.mul hf).differentiable (by simp) x)
      ((partialDeriv_smooth hf i).differentiable (by simp) x),
      partialDeriv_smul (hf.differentiable (by simp) x)]
    ring
  simp_rw [hh]
  simp only [Fin.sum_univ_two]
  ring

abbrev Form2 := Fin 2→Plane→ℝ

def frameEnergy (A B : Form2) (x : Plane) : ℝ :=
  ∑ j,((A j x)^2+(B j x)^2)

def frameHessianA (A B : Form2) (i j : Fin 2) (x : Plane) : ℝ :=
  partialDeriv i (A j) x+B i x*B j x

def frameHessianB (A B : Form2) (i j : Fin 2) (x : Plane) : ℝ :=
  partialDeriv i (B j) x-B i x*A j x

def frameCurvatureSquare (A B : Form2) (i j : Fin 2) (x : Plane) : ℝ :=
  (A i x*B j x-A j x*B i x)^2

private theorem frame_laplacianA (A B : Form2)
    (hA : ∀ i,ContDiff ℝ ∞ (A i)) (hB : ∀ i,ContDiff ℝ ∞ (B i))
    (hAcurl : ∀ i j x,partialDeriv i (A j) x=partialDeriv j (A i) x)
    (hAdiv : ∀ x,∑ i,partialDeriv i (A i) x= -(∑ i,(B i x)^2))
    (j : Fin 2) (x : Plane) :
    Laplacian.laplacian (A j) x= -2*(∑ i,B i x*partialDeriv j (B i) x) := by
  have horder (i : Fin 2) :
      partialDeriv i (partialDeriv i (A j)) x=partialDeriv j (partialDeriv i (A i)) x := by
    rw [show partialDeriv i (A j)=partialDeriv j (A i) from funext (hAcurl i j)]
    exact partialDeriv_comm_of_smooth (hA i) i j x
  have he : (fun y=>partialDeriv 0 (A 0) y+partialDeriv 1 (A 1) y)=
      fun y=>-((B 0 y)^2+(B 1 y)^2) := by
    funext y
    simpa [Fin.sum_univ_two] using hAdiv y
  have hD := congrArg (fun f : Plane→ℝ=>partialDeriv j f x) he
  rw [partialDeriv_add ((partialDeriv_smooth (hA 0) 0).differentiable (by simp) x)
    ((partialDeriv_smooth (hA 1) 1).differentiable (by simp) x),
    partialDeriv_neg,partialDeriv_add (((hB 0).pow 2).differentiable (by simp) x)
      (((hB 1).pow 2).differentiable (by simp) x),
    partialDeriv_sq ((hB 0).differentiable (by simp) x),
    partialDeriv_sq ((hB 1).differentiable (by simp) x)] at hD
  rw [laplacian_eq_planar_partials (hA j)]
  simp only [Fin.sum_univ_two,horder]
  linarith

private theorem frame_laplacianB (A B : Form2)
    (hA : ∀ i,ContDiff ℝ ∞ (A i)) (hB : ∀ i,ContDiff ℝ ∞ (B i))
    (hAcurl : ∀ i j x,partialDeriv i (A j) x=partialDeriv j (A i) x)
    (hBcurl : ∀ i j x,partialDeriv i (B j) x=
      partialDeriv j (B i) x-A i x*B j x+A j x*B i x)
    (hAdiv : ∀ x,∑ i,partialDeriv i (A i) x= -(∑ i,(B i x)^2))
    (hBdiv : ∀ x,∑ i,partialDeriv i (B i) x=∑ i,A i x*B i x)
    (j : Fin 2) (x : Plane) :
    Laplacian.laplacian (B j) x=
      2*(∑ i,partialDeriv i (A j) x*B i x)+frameEnergy A B x*B j x := by
  have horder (i : Fin 2) :
      partialDeriv i (partialDeriv i (B j)) x=
        partialDeriv j (partialDeriv i (B i)) x-
        (partialDeriv i (A i) x*B j x+A i x*partialDeriv i (B j) x)+
        (partialDeriv i (A j) x*B i x+A j x*partialDeriv i (B i) x) := by
    conv_lhs => rw [show partialDeriv i (B j)=fun y=>partialDeriv j (B i) y-
      A i y*B j y+A j y*B i y from funext (hBcurl i j)]
    rw [partialDeriv_add (((partialDeriv_smooth (hB i) j).sub ((hA i).mul (hB j))).differentiable (by simp) x)
      (((hA j).mul (hB i)).differentiable (by simp) x),
      partialDeriv_sub ((partialDeriv_smooth (hB i) j).differentiable (by simp) x)
        (((hA i).mul (hB j)).differentiable (by simp) x),
      partialDeriv_mul ((hA i).differentiable (by simp) x) ((hB j).differentiable (by simp) x),
      partialDeriv_mul ((hA j).differentiable (by simp) x) ((hB i).differentiable (by simp) x),
      partialDeriv_comm_of_smooth (hB i) i j x]
  have he : (fun y=>partialDeriv 0 (B 0) y+partialDeriv 1 (B 1) y)=
      fun y=>A 0 y*B 0 y + A 1 y*B 1 y := by
    funext y
    simpa [Fin.sum_univ_two] using hBdiv y
  have hD := congrArg (fun f : Plane→ℝ=>partialDeriv j f x) he
  rw [partialDeriv_add ((partialDeriv_smooth (hB 0) 0).differentiable (by simp) x)
      ((partialDeriv_smooth (hB 1) 1).differentiable (by simp) x),
    partialDeriv_add (((hA 0).mul (hB 0)).differentiable (by simp) x)
      (((hA 1).mul (hB 1)).differentiable (by simp) x),
    partialDeriv_mul ((hA 0).differentiable (by simp) x) ((hB 0).differentiable (by simp) x),
    partialDeriv_mul ((hA 1).differentiable (by simp) x) ((hB 1).differentiable (by simp) x),
    hAcurl j 0 x,hAcurl j 1 x] at hD
  have hdA := hAdiv x
  have hdB := hBdiv x
  simp only [Fin.sum_univ_two] at hdA hdB
  have hB0 := hBcurl 0 j x
  have hB1 := hBcurl 1 j x
  rw [laplacian_eq_planar_partials (hB j)]
  simp only [Fin.sum_univ_two,horder,frameEnergy]
  linear_combination hD - B j x*hdA + A j x*hdB - A 0 x*hB0 - A 1 x*hB1

/-- Exact Bochner square identity for the two native target-frame
components. The curvature contribution is the full ordered sum. -/
theorem hyperbolic_frame_Bochner (A B : Form2)
    (hA : ∀ i,ContDiff ℝ ∞ (A i)) (hB : ∀ i,ContDiff ℝ ∞ (B i))
    (hAcurl : ∀ i j x,partialDeriv i (A j) x=partialDeriv j (A i) x)
    (hBcurl : ∀ i j x,partialDeriv i (B j) x=
      partialDeriv j (B i) x-A i x*B j x+A j x*B i x)
    (hAdiv : ∀ x,∑ i,partialDeriv i (A i) x= -(∑ i,(B i x)^2))
    (hBdiv : ∀ x,∑ i,partialDeriv i (B i) x=∑ i,A i x*B i x)
    (x : Plane) :
    (1/2:ℝ)*Laplacian.laplacian (frameEnergy A B) x=
      ∑ i : Fin 2,∑ j : Fin 2,
        ((frameHessianA A B i j x)^2+(frameHessianB A B i j x)^2+
          frameCurvatureSquare A B i j x) := by
  have hlA := frame_laplacianA A B hA hB hAcurl hAdiv
  have hlB := frame_laplacianB A B hA hB hAcurl hBcurl hAdiv hBdiv
  have hE : frameEnergy A B=(fun y=>
      ((A 0 y)^2+(B 0 y)^2)+((A 1 y)^2+(B 1 y)^2)) := by
    funext y
    simp [frameEnergy,Fin.sum_univ_two]
  rw [hE,planar_laplacian_add (((hA 0).pow 2).add ((hB 0).pow 2))
    (((hA 1).pow 2).add ((hB 1).pow 2)),
    planar_laplacian_add ((hA 0).pow 2) ((hB 0).pow 2),
    planar_laplacian_add ((hA 1).pow 2) ((hB 1).pow 2),
    planar_laplacian_sq (hA 0),planar_laplacian_sq (hB 0),
    planar_laplacian_sq (hA 1),planar_laplacian_sq (hB 1),
    hlA 0 x,hlA 1 x,hlB 0 x,hlB 1 x]
  simp only [Fin.sum_univ_two,frameEnergy,frameHessianA,frameHessianB,frameCurvatureSquare]
  have h := hBcurl 0 1 x
  have hh : partialDeriv 1 (B 0) x=partialDeriv 0 (B 1) x+A 0 x*B 1 x-A 1 x*B 0 x := by linarith
  rw [hh]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
