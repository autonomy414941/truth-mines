/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLiouville
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskFrameBochner
import TruthMines.Core.Analysis.EllipticRegularity.Frequency.ConductivityEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The actual finite-energy hyperbolic harmonic-map Liouville theorem

For the half-plane coordinates `X = exp (2*p)`, `Y`, the metric is
`(dX²+dY²)/X²`. The native limiting Ernst equations give the exact
orthonormal-frame curl and divergence equations. Bochner and the
Euclidean mean-value inequality imply vanishing of the finite energy.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def hyperbolicZ (p Y : Plane→ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  (1/2)*Real.exp (-2*p x)*partialDeriv i Y x

def hyperbolicEnergy (p Y : Plane→ℝ) (x : Plane) : ℝ :=
  gradSq p x + ∑ i : Fin 2,(hyperbolicZ p Y i x)^2

def hyperbolicA (p : Plane→ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  2*partialDeriv i p x

def hyperbolicB (p Y : Plane→ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  Real.exp (-2*p x)*partialDeriv i Y x

theorem hyperbolicZ_smooth {p Y : Plane→ℝ} (hp : ContDiff ℝ ∞ p)
    (hY : ContDiff ℝ ∞ Y) (i : Fin 2) : ContDiff ℝ ∞ (hyperbolicZ p Y i) :=
  (contDiff_const.mul ((contDiff_const.mul hp).exp)).mul (partialDeriv_smooth hY i)

theorem hyperbolicEnergy_smooth {p Y : Plane→ℝ} (hp : ContDiff ℝ ∞ p)
    (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (hyperbolicEnergy p Y) := by
  have h : hyperbolicEnergy p Y = fun x=>gradSq p x+
      ((hyperbolicZ p Y 0 x)^2+(hyperbolicZ p Y 1 x)^2) := by
    funext x
    simp only [hyperbolicEnergy,Fin.sum_univ_two]
  rw [h]
  exact (gradSq_smooth hp).add (((hyperbolicZ_smooth hp hY 0).pow 2).add
    ((hyperbolicZ_smooth hp hY 1).pow 2))

theorem hyperbolicEnergy_nonneg (p Y : Plane→ℝ) (x : Plane) :
    0≤hyperbolicEnergy p Y x :=
  add_nonneg (gradSq_nonneg p x) (Finset.sum_nonneg fun _ _=>sq_nonneg _)

theorem frameEnergy_hyperbolic (p Y : Plane→ℝ) :
    frameEnergy (hyperbolicA p) (hyperbolicB p Y)=fun x=>4*hyperbolicEnergy p Y x := by
  funext x
  simp only [frameEnergy,hyperbolicA,hyperbolicB,hyperbolicEnergy,hyperbolicZ,gradSq,
    Fin.sum_univ_two]
  ring

private theorem hyperbolicA_diff {p : Plane→ℝ} (hp : ContDiff ℝ ∞ p)
    (i j : Fin 2) (x : Plane) :
    partialDeriv i (hyperbolicA p j) x=2*partialDeriv i (partialDeriv j p) x := by
  exact partialDeriv_smul ((partialDeriv_smooth hp j).differentiable (by simp) x)

private theorem hyperbolicB_diff {p Y : Plane→ℝ} (hp : ContDiff ℝ ∞ p)
    (hY : ContDiff ℝ ∞ Y) (i j : Fin 2) (x : Plane) :
    partialDeriv i (hyperbolicB p Y j) x=
      -hyperbolicA p i x*hyperbolicB p Y j x+
        Real.exp (-2*p x)*partialDeriv i (partialDeriv j Y) x := by
  have hs : ContDiff ℝ ∞ (fun y=> -2*p y) := contDiff_const.mul hp
  have he : partialDeriv i (fun y=>Real.exp (-2*p y)) x=
      Real.exp (-2*p x)*(-2*partialDeriv i p x) := by
    have hm := partialDeriv_smul (k:=i) (c:=-2) (hp.differentiable (by simp) x)
    unfold partialDeriv at hm ⊢
    rw [((hs.differentiable (by simp) x).hasFDerivAt.exp.fderiv),
      smul_apply,smul_eq_mul,hm]
  unfold hyperbolicB hyperbolicA
  rw [partialDeriv_mul (hs.exp.differentiable (by simp) x)
    ((partialDeriv_smooth hY j).differentiable (by simp) x),he]
  ring

/-- Bochner subharmonicity for the actual zero-force scalar Ernst equations,
not a hypothesis on a surrogate energy. -/
theorem hyperbolic_harmonic_energy_subharmonic {p Y : Plane→ℝ}
    (hp : ContDiff ℝ ∞ p) (hY : ContDiff ℝ ∞ Y)
    (hpde : ∀x,Laplacian.laplacian p x= -2*(∑ i : Fin 2,(hyperbolicZ p Y i x)^2))
    (hYde : ∀x,Laplacian.laplacian Y x=
      4*(∑ i : Fin 2,partialDeriv i p x*partialDeriv i Y x))
    (x : Plane) : 0≤Laplacian.laplacian (hyperbolicEnergy p Y) x := by
  have hA : ∀i,ContDiff ℝ ∞ (hyperbolicA p i) :=
    fun i=>contDiff_const.mul (partialDeriv_smooth hp i)
  have hB : ∀i,ContDiff ℝ ∞ (hyperbolicB p Y i) :=
    fun i=>((contDiff_const.mul hp).exp).mul (partialDeriv_smooth hY i)
  have hAcurl : ∀i j x,partialDeriv i (hyperbolicA p j) x=
      partialDeriv j (hyperbolicA p i) x := by
    intro i j x
    rw [hyperbolicA_diff hp,hyperbolicA_diff hp,partialDeriv_comm_of_smooth hp]
  have hBcurl : ∀i j x,partialDeriv i (hyperbolicB p Y j) x=
      partialDeriv j (hyperbolicB p Y i) x-
        hyperbolicA p i x*hyperbolicB p Y j x+hyperbolicA p j x*hyperbolicB p Y i x := by
    intro i j x
    rw [hyperbolicB_diff hp hY,hyperbolicB_diff hp hY,partialDeriv_comm_of_smooth hY i j x]
    ring
  have hAdiv : ∀ x,∑ i,partialDeriv i (hyperbolicA p i) x=
      -(∑ i,(hyperbolicB p Y i x)^2) := by
    intro y
    have h := hpde y
    rw [laplacian_eq_planar_partials hp] at h
    simp only [Fin.sum_univ_two,hyperbolicZ] at h
    simp only [Fin.sum_univ_two,hyperbolicA_diff hp,hyperbolicB]
    linear_combination 2*h
  have hBdiv : ∀ x,∑ i,partialDeriv i (hyperbolicB p Y i) x=
      ∑ i,hyperbolicA p i x*hyperbolicB p Y i x := by
    intro y
    have h := hYde y
    rw [laplacian_eq_planar_partials hY] at h
    simp only [Fin.sum_univ_two] at h
    simp only [Fin.sum_univ_two,hyperbolicB_diff hp hY,hyperbolicA,hyperbolicB]
    linear_combination Real.exp (-2*p y)*h
  have h := hyperbolic_frame_Bochner (hyperbolicA p) (hyperbolicB p Y)
    hA hB hAcurl hBcurl hAdiv hBdiv x
  rw [frameEnergy_hyperbolic,planar_laplacian_const_mul (hyperbolicEnergy_smooth hp hY)] at h
  have hn : 0≤∑ i : Fin 2,∑ j : Fin 2,
      ((frameHessianA (hyperbolicA p) (hyperbolicB p Y) i j x)^2+
        (frameHessianB (hyperbolicA p) (hyperbolicB p Y) i j x)^2+
        frameCurvatureSquare (hyperbolicA p) (hyperbolicB p Y) i j x) :=
    Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- Every entire finite-energy harmonic map in the native half-plane
coordinate equations has constant p and Y. -/
theorem hyperbolic_harmonic_finite_energy_constant {p Y : Plane→ℝ}
    (hp : ContDiff ℝ ∞ p) (hY : ContDiff ℝ ∞ Y)
    (hpde : ∀x,Laplacian.laplacian p x= -2*(∑ i : Fin 2,(hyperbolicZ p Y i x)^2))
    (hYde : ∀x,Laplacian.laplacian Y x=
      4*(∑ i : Fin 2,partialDeriv i p x*partialDeriv i Y x))
    (hI : Integrable (hyperbolicEnergy p Y) volume) :
    (∀x,p x=p 0) ∧ (∀x,Y x=Y 0) := by
  have hE := integrable_nonnegative_subharmonic_zero (hyperbolicEnergy_smooth hp hY)
    (hyperbolicEnergy_nonneg p Y) (hyperbolic_harmonic_energy_subharmonic hp hY hpde hYde) hI
  have hg (x : Plane) : gradSq p x=0 := by
    have h := hE x
    unfold hyperbolicEnergy at h
    have hn : 0≤∑ i : Fin 2,(hyperbolicZ p Y i x)^2 :=
      Finset.sum_nonneg fun _ _=>sq_nonneg _
    linarith [gradSq_nonneg p x]
  have hZ (i : Fin 2) (x : Plane) : hyperbolicZ p Y i x=0 := by
    have h := hE x
    unfold hyperbolicEnergy at h
    rw [hg x,zero_add] at h
    have hn := Finset.single_le_sum (f:=fun j : Fin 2=>(hyperbolicZ p Y j x)^2)
      (fun j _=>sq_nonneg _) (Finset.mem_univ i)
    rw [h] at hn
    nlinarith
  have hYg (x : Plane) : gradSq Y x=0 := by
    have hD (i : Fin 2) : partialDeriv i Y x=0 := by
      have h := hZ i x
      unfold hyperbolicZ at h
      exact (mul_eq_zero.mp h).resolve_left (ne_of_gt
        (mul_pos (by norm_num : 0<(1/2:ℝ)) (Real.exp_pos _)))
    simp [gradSq,hD]
  exact ⟨fun x=>is_const_of_fderiv_eq_zero (hp.differentiable (by simp))
    (fun z=>fderiv_eq_zero_of_gradSq_eq_zero (hg z)) x 0,
    fun x=>is_const_of_fderiv_eq_zero (hY.differentiable (by simp))
      (fun z=>fderiv_eq_zero_of_gradSq_eq_zero (hYg z)) x 0⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
