module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.MazurDivergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prolate orbit coordinates and the scalar Mazur operator

This provides the real orbit plane and its Laplace weights
$r^2-c^2$ and $1-y^2$. In particular the logarithm of the squared Weyl
radius has zero weighted Laplacian, whereas the squared radial coordinate
has strictly positive weighted Laplacian in the exterior.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian.Ernst

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem directional_mul_real (v : E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directional v (fun p => f p * g p) x =
      directional v f x * g x + f x * directional v g x := by
  unfold directional
  rw [fderiv_fun_mul' hf hg]
  simp [mul_comm, add_comm]

theorem directional_add_real (v : E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directional v (fun p => f p + g p) x = directional v f x + directional v g x := by
  simp [directional, fderiv_fun_add hf hg]

theorem directional_sub_real (v : E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directional v (fun p => f p - g p) x = directional v f x - directional v g x := by
  simp [directional, fderiv_fun_sub hf hg]

private theorem directional_log (v : E) {f : E → ℝ} {x : E}
    (h : DifferentiableAt ℝ f x) (hne : f x ≠ 0) :
    directional v (fun p => Real.log (f p)) x = directional v f x / f x := by
  unfold directional
  change (fderiv ℝ (Real.log ∘ f) x) v = _
  rw [((Real.hasDerivAt_log hne).comp_hasFDerivAt x h.hasFDerivAt).fderiv]
  simp [div_eq_mul_inv, mul_comm]

/-- Meridional prolate coordinates $(r,y)$ on the orbit plane. -/
abbrev OrbitPoint := ℝ × ℝ

def radial : OrbitPoint := (1, 0)
def polar : OrbitPoint := (0, 1)

def directions (i : Fin 2) : OrbitPoint := if i = 0 then radial else polar

def radiusSq (z : OrbitPoint) : ℝ := z.1 ^ 2
def radialWeight (c : ℝ) (z : OrbitPoint) : ℝ := z.1 ^ 2 - c ^ 2
def polarWeight (z : OrbitPoint) : ℝ := 1 - z.2 ^ 2
/-- Squared Weyl radius $\rho^2=(r^2-c^2)(1-y^2)$. -/
def densitySq (c : ℝ) (z : OrbitPoint) : ℝ := radialWeight c z * polarWeight z
/-- Pullback weights in the radial and polar directions, respectively. -/
def weights (c : ℝ) (i : Fin 2) (z : OrbitPoint) : ℝ := if i = 0 then radialWeight c z else polarWeight z

def logDensity (c : ℝ) (z : OrbitPoint) : ℝ := Real.log (radialWeight c z) + Real.log (polarWeight z)

theorem d_fst (v x : OrbitPoint) : directional v Prod.fst x = v.1 := by
  have h : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  simp [directional, h.fderiv]

theorem d_snd (v x : OrbitPoint) : directional v Prod.snd x = v.2 := by
  have h : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  simp [directional, h.fderiv]

private theorem d_coord_sq (v x : OrbitPoint) (f : OrbitPoint → ℝ) (hf : DifferentiableAt ℝ f x) :
    directional v (fun z => (f z)^2) x = 2 * f x * directional v f x := by
  simp only [pow_two]
  rw [directional_mul_real v hf hf]
  ring

theorem d_radiusSq (v x : OrbitPoint) : directional v radiusSq x = 2 * x.1 * v.1 := by
  unfold radiusSq
  rw [d_coord_sq v x Prod.fst differentiableAt_fst, d_fst]

theorem directional_radialWeight (c : ℝ) (v x : OrbitPoint) : directional v (radialWeight c) x = 2 * x.1 * v.1 := by
  have hh : DifferentiableAt ℝ radiusSq x := by unfold radiusSq; fun_prop
  change directional v (fun p => radiusSq p - c^2) x = _
  rw [directional_sub_real v hh (differentiableAt_const _), d_radiusSq]
  simp [directional]

theorem directional_polarWeight (v x : OrbitPoint) : directional v polarWeight x = -2 * x.2 * v.2 := by
  have hh : DifferentiableAt ℝ (fun z : OrbitPoint => z.2 ^ 2) x := by fun_prop
  unfold polarWeight
  rw [directional_sub_real v (differentiableAt_const _) hh,
    d_coord_sq v x Prod.snd differentiableAt_snd, d_snd]
  simp [directional]

private theorem d_logDensity {c : ℝ} {x : OrbitPoint} (v : OrbitPoint)
    (ha : 0 < radialWeight c x) (hb : 0 < polarWeight x) :
    directional v (logDensity c) x = (2*x.1*v.1)/(radialWeight c x) - (2*x.2*v.2)/(polarWeight x) := by
  have hA : DifferentiableAt ℝ (radialWeight c) x := by unfold radialWeight; fun_prop
  have hB : DifferentiableAt ℝ polarWeight x := by unfold polarWeight; fun_prop
  have hLA : DifferentiableAt ℝ (fun p => Real.log (radialWeight c p)) x :=
    (Real.hasDerivAt_log (ne_of_gt ha)).differentiableAt.comp x hA
  have hLB : DifferentiableAt ℝ (fun p => Real.log (polarWeight p)) x :=
    (Real.hasDerivAt_log (ne_of_gt hb)).differentiableAt.comp x hB
  unfold logDensity
  rw [directional_add_real v hLA hLB, directional_log v hA (ne_of_gt ha),
    directional_log v hB (ne_of_gt hb), directional_radialWeight, directional_polarWeight]
  simp [sub_eq_add_neg, neg_div]

theorem log_harmonic {c : ℝ} {x : OrbitPoint} (ha : 0 < radialWeight c x) (hb : 0 < polarWeight x) :
    weightedLaplacian directions (weights c) (logDensity c) x = 0 := by
  have hAc : Continuous (radialWeight c) := by unfold radialWeight; fun_prop
  have hBc : Continuous polarWeight := by unfold polarWeight; fun_prop
  have ha' : ∀ᶠ p in 𝓝 x, 0 < radialWeight c p := hAc.continuousAt (Ioi_mem_nhds ha)
  have hb' : ∀ᶠ p in 𝓝 x, 0 < polarWeight p := hBc.continuousAt (Ioi_mem_nhds hb)
  have hnear := ha'.and hb'
  have hA : (fun p => radialWeight c p * directional radial (logDensity c) p) =ᶠ[𝓝 x]
      (fun p => 2 * p.1) := by
    filter_upwards [hnear] with p hp
    rw [d_logDensity radial hp.1 hp.2]
    simp [radial, mul_div_cancel₀ _ (ne_of_gt hp.1)]
  have hB : (fun p => polarWeight p * directional polar (logDensity c) p) =ᶠ[𝓝 x]
      (fun p => -2 * p.2) := by
    filter_upwards [hnear] with p hp
    rw [d_logDensity polar hp.1 hp.2]
    simp [polar, ← neg_div, mul_comm (polarWeight p), div_mul_cancel₀ _ (ne_of_gt hp.2)]
  rw [weightedLaplacian, weightedDivergence, Fin.sum_univ_two]
  change directional radial (fun p => radialWeight c p * directional radial (logDensity c) p) x +
    directional polar (fun p => polarWeight p * directional polar (logDensity c) p) x = 0
  rw [directional_congr radial hA, directional_congr polar hB,
    directional_mul_real radial (differentiableAt_const _) differentiableAt_fst,
    directional_mul_real polar (differentiableAt_const _) differentiableAt_snd, d_fst, d_snd]
  simp [directional, radial, polar]


theorem weightedLaplacian_radiusSq (c : ℝ) (x : OrbitPoint) :
    weightedLaplacian directions (weights c) radiusSq x = 6 * x.1^2 - 2*c^2 := by
  have hA : DifferentiableAt ℝ (radialWeight c) x := by unfold radialWeight; fun_prop
  have h2 : DifferentiableAt ℝ (fun p : OrbitPoint => 2 * p.1) x := by fun_prop
  have hR : (fun p => radialWeight c p * directional radial radiusSq p) = (fun p => radialWeight c p * (2 * p.1)) := by
    funext p
    simp [d_radiusSq, radial]
  have hP : (fun p => polarWeight p * directional polar radiusSq p) = (fun _ => 0) := by
    funext p
    simp [d_radiusSq, polar]
  rw [weightedLaplacian, weightedDivergence, Fin.sum_univ_two]
  change directional radial (fun p => radialWeight c p * directional radial radiusSq p) x +
    directional polar (fun p => polarWeight p * directional polar radiusSq p) x = _
  rw [hR, hP, directional_mul_real radial hA h2, directional_radialWeight,
    directional_mul_real radial (differentiableAt_const _) differentiableAt_fst, d_fst]
  simp [directional, radial, radialWeight]
  ring


private theorem directional_affine_real (v : E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a b : ℝ) :
    directional v (fun p => f p + a * g p + b) x =
      directional v f x + a * directional v g x := by
  have hmul : DifferentiableAt ℝ (fun p => a * g p) x :=
    (differentiableAt_const a).fun_mul hg
  rw [directional_add_real v (hf.fun_add hmul) (differentiableAt_const b),
    directional_add_real v hf hmul, directional_mul_real v (differentiableAt_const a) hg]
  simp [directional]

theorem weightedLaplacian_affine {ι : Type*} [Fintype ι]
    (e : ι → E) (w : ι → E → ℝ) {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (a b : ℝ) :
    weightedLaplacian e w (fun p => f p + a * g p + b) x =
      weightedLaplacian e w f x + a * weightedLaplacian e w g x := by
  classical
  have hterm (i : ι) :
      directional (e i) (fun p => w i p * directional (e i) (fun q => f q + a * g q + b) p) x =
        directional (e i) (fun p => w i p * directional (e i) f p) x +
          a * directional (e i) (fun p => w i p * directional (e i) g p) x := by
    have heq :
        (fun p => w i p * directional (e i) (fun q => f q + a * g q + b) p) =ᶠ[𝓝 x]
          (fun p => w i p * directional (e i) f p + a * (w i p * directional (e i) g p) + 0) := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with p hfp hgp
      rw [directional_affine_real (e i) (hfp.differentiableAt (by simp)) (hgp.differentiableAt (by simp))]
      ring
    rw [directional_congr (e i) heq, directional_affine_real (e i)
      ((hw i).fun_mul ((directional_contDiffAt (n := 1) (e i) hf).differentiableAt (by simp)))
      ((hw i).fun_mul ((directional_contDiffAt (n := 1) (e i) hg).differentiableAt (by simp)))]
  unfold weightedLaplacian weightedDivergence
  simp only [smul_eq_mul, hterm, Finset.sum_add_distrib, Finset.mul_sum]

/-- Exterior strip for a rod of half-length $c$. -/
def domain (c : ℝ) : Set OrbitPoint := Ioi c ×ˢ Ioo (-1) 1

private theorem continuous_radialWeight (c : ℝ) : Continuous (radialWeight c) := by unfold radialWeight; fun_prop
private theorem continuous_polarWeight : Continuous polarWeight := by unfold polarWeight; fun_prop
theorem continuous_densitySq (c : ℝ) : Continuous (densitySq c) := (continuous_radialWeight c).mul continuous_polarWeight
theorem differentiableAt_weight (c : ℝ) (i : Fin 2) (p : OrbitPoint) : DifferentiableAt ℝ (weights c i) p := by
  by_cases h : i = 0
  · have he : weights c i = radialWeight c := by funext q; simp [weights, h]
    rw [he]; unfold radialWeight; fun_prop
  · have he : weights c i = polarWeight := by funext q; simp [weights, h]
    rw [he]; unfold polarWeight; fun_prop

theorem radialWeight_pos {c : ℝ} (hc : 0 ≤ c) {p : OrbitPoint} (hp : p ∈ domain c) :
    0 < radialWeight c p := by
  have h₁ : c < p.1 := hp.1
  have h₂ : 0 < p.1 + c := by linarith
  unfold radialWeight
  nlinarith [mul_pos (sub_pos.mpr h₁) h₂]

theorem polarWeight_pos {c : ℝ} {p : OrbitPoint} (hp : p ∈ domain c) :
    0 < polarWeight p := by
  have h₁ : -1 < p.2 := hp.2.1
  have h₂ : p.2 < 1 := hp.2.2
  unfold polarWeight
  nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < 1+p.2 by linarith)]

theorem logDensity_smooth {c : ℝ} {p : OrbitPoint}
    (hA : 0 < radialWeight c p) (hB : 0 < polarWeight p) : ContDiffAt ℝ 2 (logDensity c) p := by
  have ha : ContDiffAt ℝ 2 (radialWeight c) p := by unfold radialWeight; fun_prop
  have hb : ContDiffAt ℝ 2 polarWeight p := by unfold polarWeight; fun_prop
  exact ((Real.contDiffAt_log.mpr (ne_of_gt hA)).comp p ha).add
    ((Real.contDiffAt_log.mpr (ne_of_gt hB)).comp p hb)

theorem isOpen_domain (c : ℝ) : IsOpen (domain c) := isOpen_Ioi.prod isOpen_Ioo

end
end TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
