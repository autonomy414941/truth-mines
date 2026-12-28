module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodComparison
public import TruthMines.Results.WeylBlackLens.Projection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Change from the Weyl half-plane to a spherical strip
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

open TruthMines.Core.Geometry.Lorentzian.Ernst (directional directional_add_real
  directional_sub_real directional_mul_real directional_congr directional_contDiffAt
  weightedLaplacian weightedDivergence)
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

namespace Sphere

variable {p : Plane} {b : ℝ}

open Weyl

def sine (p : Plane) := Real.sqrt (polarWeight p)

theorem sine_pos (hp : p ∈ domain 0) : 0 < sine p :=
  Real.sqrt_pos.mpr (polarWeight_pos hp)

theorem sine_sq (hp : p ∈ domain 0) : sine p ^ 2 = 1-p.2^2 :=
  Real.sq_sqrt (polarWeight_pos hp).le

theorem sine_C2 (hp : p ∈ domain 0) : ContDiffAt ℝ 2 sine p :=
  ContDiffAt.sqrt (f := polarWeight) (by unfold polarWeight; fun_prop) (polarWeight_pos hp).ne'

theorem sine_diff (hp : p ∈ domain 0) : DifferentiableAt ℝ sine p :=
  (sine_C2 hp).differentiableAt (by simp)

theorem sine_rate (hp : p ∈ domain 0) (v : Plane) :
    directional v sine p = -p.2 * v.2 * (sine p)⁻¹ := by
  have hd : DifferentiableAt ℝ polarWeight p := by unfold polarWeight; fun_prop
  have hr := ((Real.hasDerivAt_sqrt (polarWeight_pos hp).ne').comp_hasFDerivAt p
    hd.hasFDerivAt).fderiv
  change fderiv ℝ (Real.sqrt ∘ polarWeight) p v = _
  rw [hr]
  change (1/(2*sine p)) * directional v polarWeight p = _
  rw [directional_polarWeight]
  ring

theorem meridian_pos (b : ℝ) (hp : p ∈ domain 0) : 0 < (meridian b p).1 :=
  mul_pos hp.1 (sine_pos hp)

theorem meridian_C2 (b : ℝ) (hp : p ∈ domain 0) : ContDiffAt ℝ 2 (meridian b) p :=
  (contDiffAt_fst.mul (sine_C2 hp)).prodMk
    (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_snd))

theorem meridian_diff (b : ℝ) (hp : p ∈ domain 0) : DifferentiableAt ℝ (meridian b) p :=
  (meridian_C2 b hp).differentiableAt (by simp)

theorem meridian_rate (b : ℝ) (hp : p ∈ domain 0) (v : Plane) :
    fderiv ℝ (meridian b) p v =
      (v.1*sine p + p.1*(-p.2*v.2*(sine p)⁻¹), v.1*p.2+p.1*v.2) := by
  have ht := (differentiableAt_fst.fun_mul (sine_diff hp)).hasFDerivAt
  have hx : DifferentiableAt ℝ (fun p : Plane => b/2 + p.1*p.2) p := by fun_prop
  have he := (ht.prodMk hx.hasFDerivAt).fderiv
  change fderiv ℝ (fun q : Plane => (q.1*sine q,b/2+q.1*q.2)) p v = _
  rw [he,ContinuousLinearMap.prod_apply]
  change (directional v (fun q : Plane => q.1*sine q) p,
    directional v (fun q : Plane => b/2+q.1*q.2) p) = _
  rw [directional_mul_real v differentiableAt_fst (sine_diff hp),d_fst,sine_rate hp,
    directional_add_real v (differentiableAt_const _) (differentiableAt_fst.fun_mul
      differentiableAt_snd),directional_mul_real v differentiableAt_fst differentiableAt_snd,
    d_fst,d_snd]
  simp [directional]

theorem pullback_rate {f : Plane → ℝ} (hp : p ∈ domain 0)
    (hf : DifferentiableAt ℝ f (meridian b p)) (v : Plane) :
    directional v (f ∘ meridian b) p =
      (v.1*sine p + p.1*(-p.2*v.2*(sine p)⁻¹)) * fderiv ℝ f (meridian b p) (dir 0) +
      (v.1*p.2+p.1*v.2) * fderiv ℝ f (meridian b p) (dir 1) := by
  have he (a c : ℝ) : (a,c) = a • dir 0 + c • dir 1 := by
    simp [dir,Prod.smul_mk,Prod.mk_add_mk]
  rw [directional,fderiv_comp p hf (meridian_diff b hp),ContinuousLinearMap.comp_apply,
    meridian_rate b hp,he (v.1*sine p+_),map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

end Sphere

end

/-! ## The weighted spherical Laplacian of the squared lapse -/

open TruthMines.Core.Geometry.Lorentzian.Ernst (directional directional_add_real
  directional_sub_real directional_mul_real directional_congr directional_contDiffAt
  weightedLaplacian weightedDivergence)
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

namespace Sphere

variable {p : Plane} {b : ℝ}

open Weyl

variable {w : Weyl} {S : Finset ℝ}

def liftLapse (w : Weyl) (b : ℝ) := w.lapseSq ∘ meridian b

def liftFlux (w : Weyl) (b : ℝ) (i : Fin 2) := w.lapseFlux i ∘ meridian b

def slope (p : Plane) := p.2 * (sine p)⁻¹

theorem slope_diff (hp : p ∈ domain 0) : DifferentiableAt ℝ slope p :=
  differentiableAt_snd.fun_mul ((sine_diff hp).inv (sine_pos hp).ne')

theorem slope_rate (hp : p ∈ domain 0) : directional radial slope p = 0 := by
  unfold slope
  rw [directional_mul_real radial differentiableAt_snd ((sine_diff hp).fun_inv (sine_pos hp).ne'),
    d_snd,directional,inv_rate (sine_diff hp) (sine_pos hp).ne',
    show fderiv ℝ sine p radial = _ from sine_rate hp radial]
  simp [radial]

theorem radial_lapse (h : w.Chart S) (hc : w.TimeSlices b) (hp : p ∈ domain 0) :
    p.1^2 * directional radial (liftLapse w b) p = p.1 * liftFlux w b 0 p +
      p.1 * slope p * liftFlux w b 1 p := by
  have hy := meridian_pos b hp
  rw [liftLapse,pullback_rate hp ((h.lapse_C2 hc hy).differentiableAt (by simp)),
    h.rate_lapse hc hy,h.rate_lapse hc hy]
  change p.1^2 * ((1*sine p+p.1*(-p.2*0*(sine p)⁻¹)) *
      ((p.1*sine p)⁻¹ * liftFlux w b 0 p) + (1*p.2+p.1*0) *
      ((p.1*sine p)⁻¹ * liftFlux w b 1 p)) = _
  unfold slope
  have hr : 0 < p.1 := hp.1
  field_simp [(sine_pos hp).ne']
  ring

theorem polar_lapse (h : w.Chart S) (hc : w.TimeSlices b) (hp : p ∈ domain 0) :
    polarWeight p * directional polar (liftLapse w b) p =
      sine p * liftFlux w b 1 p - p.2 * liftFlux w b 0 p := by
  have hy := meridian_pos b hp
  rw [liftLapse,pullback_rate hp ((h.lapse_C2 hc hy).differentiableAt (by simp)),
    h.rate_lapse hc hy,h.rate_lapse hc hy,polarWeight,← sine_sq hp]
  change sine p ^ 2 * ((0*sine p+p.1*(-p.2*1*(sine p)⁻¹)) *
      ((p.1*sine p)⁻¹ * liftFlux w b 0 p) + (0*p.2+p.1*1) *
      ((p.1*sine p)⁻¹ * liftFlux w b 1 p)) = _
  have hr : 0 < p.1 := hp.1
  field_simp [(sine_pos hp).ne']
  ring

theorem expanded_laplacian (h : w.Chart S) (hc : w.TimeSlices b) (hp : p ∈ domain 0) :
    weightedLaplacian directions (weights 0) (liftLapse w b) p =
      p.1 * directional radial (liftFlux w b 0) p +
      p.1 * slope p * directional radial (liftFlux w b 1) p +
      sine p * directional polar (liftFlux w b 1) p -
      p.2 * directional polar (liftFlux w b 0) p := by
  have hd (a) : DifferentiableAt ℝ (liftFlux w b a) p :=
    (h.diff_lapseFlux hc (meridian_pos b hp) a).comp p (meridian_diff b hp)
  have he : (fun q : Plane => q.1^2 * directional radial (liftLapse w b) q) =ᶠ[𝓝 p]
      fun q => q.1 * liftFlux w b 0 q + q.1 * slope q * liftFlux w b 1 q :=
    ((isOpen_domain 0).eventually_mem hp).mono fun _ hq => radial_lapse h hc hq
  have ht : (fun q => polarWeight q * directional polar (liftLapse w b) q) =ᶠ[𝓝 p]
      fun q => sine q * liftFlux w b 1 q - q.2 * liftFlux w b 0 q :=
    ((isOpen_domain 0).eventually_mem hp).mono fun _ hq => polar_lapse h hc hq
  simp only [weightedLaplacian,weightedDivergence,Fin.sum_univ_two,directions,weights,
    ↓reduceIte,show (1 : Fin 2) ≠ 0 from by decide,radialWeight,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sub_zero,smul_eq_mul]
  have hs := differentiableAt_fst.fun_mul (slope_diff hp)
  rw [directional_congr radial he,directional_congr polar ht,
    directional_add_real _ (differentiableAt_fst.fun_mul (hd 0)) (hs.fun_mul (hd 1)),
    directional_sub_real _ ((sine_diff hp).fun_mul (hd 1)) (differentiableAt_snd.fun_mul (hd 0)),
    directional_mul_real _ differentiableAt_fst (hd 0),directional_mul_real _ hs (hd 1),
    directional_mul_real _ differentiableAt_fst (slope_diff hp),
    directional_mul_real _ (sine_diff hp) (hd 1),directional_mul_real _ differentiableAt_snd (hd 0),
    d_fst,d_snd,sine_rate hp,slope_rate hp]
  simp only [slope,radial,polar]
  ring

theorem laplace_nonneg (h : w.Vacuum S) (hc : w.TimeSlices b) (hp : p ∈ domain 0) :
    0 ≤ weightedLaplacian directions (weights 0) (liftLapse w b) p := by
  have hr : 0 < p.1 := hp.1
  have hy := meridian_pos b hp
  have ht := mul_nonneg (div_pos hr (sine_pos hp)).le (h.lapse_subharmonic hc hy)
  rw [expanded_laplacian h.toChart hc hp]
  unfold liftFlux
  simp only [pullback_rate hp (h.diff_lapseFlux hc hy _),slope,radial,polar]
  convert ht using 1
  field_simp [(sine_pos hp).ne']
  linear_combination p.1 * sine p * (fderiv ℝ (w.lapseFlux 0) (meridian b p) (dir 0) +
    fderiv ℝ (w.lapseFlux 1) (meridian b p) (dir 1)) * sine_sq hp

end Sphere

end

end TruthMines.Results.WeylBlackLens
