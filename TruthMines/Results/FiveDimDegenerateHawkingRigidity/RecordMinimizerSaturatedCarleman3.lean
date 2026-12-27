/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.RecordMinimizerCarlemanCalibration3

/-!
# Diophantine-Free Saturated Carleman Unique Continuation in the Subcritical Twist Regime (`ℬ < 1`)

Proves `subcritical_model_unique_continuation3` (the full subcritical part `(1)` of
`Claim.sharp_twist_ratio_degenerate_horizon_unique_continuation_dichotomy` in `Statement.lean`):
for every doubly-characteristic degenerate Killing-horizon scalar model operator
`M : DegenerateHorizonModelOpData` on `[0, r₀) × 𝕋²` with irrational angular-velocity ratio
`M.Ω₁ ≠ 0 ∧ Irrational (M.Ω₂ / M.Ω₁)` (Diophantine and transcendental Liouville slopes alike) and
subcritical transverse twist ratio `M.twistRatioSq < 1` (`ℬ < 1`), and for arbitrary smooth
`(2π, 2π)`-periodic (possibly non-flat and non-autonomous) lower-order perturbations
`V₀ r ∂_r + V₁ ∂_{φ₁} + V₂ ∂_{φ₂} + W`, every smooth `(2π, 2π)`-periodic `O(r^∞)`-flat solution `u`
of `(P₀ + V₀ r ∂_r + V₁ ∂_{φ₁} + V₂ ∂_{φ₂} + W) u = 0` on `modelPosSlab3 M.r₀` vanishes identically
on `modelPosSlab3 r_final` for some `r_final ∈ (0, M.r₀]`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset intervalIntegral Matrix MeasureTheory Real Set
open scoped ContDiff Interval Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 4. Smooth Cylinder Cutoff, PDE Chain Rule, and Parametric Fourier Mode Derivatives -/

lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hlt : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    linarith
  have hpos : 0 < 2 * Real.exp (1 / 2 : ℝ) := by positivity
  have hmul := mul_lt_mul_of_pos_left hlt hpos
  have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

/-- Smooth cylinder cutoff `χ_{T₁}(t) = smoothTransition (2 (t - T₁) - 1 / 2)`, identically `0` on
`(-∞, T₁ + 1 / 4]` (in an open neighborhood of `T₁`) and identically `1` on `[T₁ + 3 / 4, ∞)`
(in an open neighborhood of `[T₁ + 1, ∞)`). -/
def cylCutoff (T₁ t : ℝ) : ℝ :=
  smoothTransition (2 * (t - T₁) - 1 / 2)

lemma contDiff_cylCutoff (T₁ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cylCutoff T₁) := by
  unfold cylCutoff
  exact smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)

lemma cylCutoff_eventually_zero {T₁ t : ℝ} (ht : t < T₁ + 1 / 4) :
    cylCutoff T₁ =ᶠ[𝓝 t] 0 := by
  filter_upwards [gt_mem_nhds ht] with s hs
  unfold cylCutoff
  exact smoothTransition.zero_of_nonpos (by linarith)

lemma cylCutoff_eventually_one {T₁ t : ℝ} (ht : T₁ + 3 / 4 < t) :
    cylCutoff T₁ =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [lt_mem_nhds ht] with s hs
  unfold cylCutoff
  exact smoothTransition.one_of_one_le (by linarith)

lemma hasDerivAt_mkVec3_one {f : Vec3 → ℝ} {r₀ r φ₁ φ₂ : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (modelSlab3 r₀)) (hr : r < r₀) :
    HasDerivAt (fun s => f (mkVec3 r s φ₂)) (pderiv3 1 f (mkVec3 r φ₁ φ₂)) φ₁ := by
  let z := mkVec3 r φ₁ φ₂
  have hz : z ∈ modelSlab3 r₀ := hr
  have hdf : DifferentiableAt ℝ f z :=
    (hf.contDiffAt ((isOpen_modelSlab3 r₀).mem_nhds hz)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s : ℝ => (s - φ₁) • basisVec3 1) (basisVec3 1) φ₁ := by
    simpa using ((hasDerivAt_id φ₁).sub_const φ₁).smul_const (basisVec3 1)
  have hγ : HasDerivAt (fun s : ℝ => z + (s - φ₁) • basisVec3 1) (basisVec3 1) φ₁ :=
    ((hasDerivAt_const φ₁ z).add h1).congr_deriv (zero_add _)
  have hz0 : z + (φ₁ - φ₁) • basisVec3 1 = z := by simp
  have hdf' : DifferentiableAt ℝ f (z + (φ₁ - φ₁) • basisVec3 1) := by rwa [hz0]
  have hcomp0 := hdf'.hasFDerivAt.comp_hasDerivAt φ₁ hγ
  have hcomp : HasDerivAt (fun s : ℝ => f (z + (s - φ₁) • basisVec3 1))
      (fderiv ℝ f z (basisVec3 1)) φ₁ := by
    simpa only [Function.comp_def, hz0] using hcomp0
  have hpath : (fun s : ℝ => f (z + (s - φ₁) • basisVec3 1)) = fun s : ℝ => f (mkVec3 r s φ₂) := by
    ext s; congr 1; ext a; fin_cases a <;> simp [z, mkVec3, basisVec3, EuclideanSpace.single]
  rw [← hpath]
  exact hcomp

lemma hasDerivAt_mkVec3_two {f : Vec3 → ℝ} {r₀ r φ₁ φ₂ : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (modelSlab3 r₀)) (hr : r < r₀) :
    HasDerivAt (fun s => f (mkVec3 r φ₁ s)) (pderiv3 2 f (mkVec3 r φ₁ φ₂)) φ₂ := by
  let z := mkVec3 r φ₁ φ₂
  have hz : z ∈ modelSlab3 r₀ := hr
  have hdf : DifferentiableAt ℝ f z :=
    (hf.contDiffAt ((isOpen_modelSlab3 r₀).mem_nhds hz)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s : ℝ => (s - φ₂) • basisVec3 2) (basisVec3 2) φ₂ := by
    simpa using ((hasDerivAt_id φ₂).sub_const φ₂).smul_const (basisVec3 2)
  have hγ : HasDerivAt (fun s : ℝ => z + (s - φ₂) • basisVec3 2) (basisVec3 2) φ₂ :=
    ((hasDerivAt_const φ₂ z).add h1).congr_deriv (zero_add _)
  have hz0 : z + (φ₂ - φ₂) • basisVec3 2 = z := by simp
  have hdf' : DifferentiableAt ℝ f (z + (φ₂ - φ₂) • basisVec3 2) := by rwa [hz0]
  have hcomp0 := hdf'.hasFDerivAt.comp_hasDerivAt φ₂ hγ
  have hcomp : HasDerivAt (fun s : ℝ => f (z + (s - φ₂) • basisVec3 2))
      (fderiv ℝ f z (basisVec3 2)) φ₂ := by
    simpa only [Function.comp_def, hz0] using hcomp0
  have hpath : (fun s : ℝ => f (z + (s - φ₂) • basisVec3 2)) = fun s : ℝ => f (mkVec3 r φ₁ s) := by
    ext s; congr 1; ext a; fin_cases a <;> simp [z, mkVec3, basisVec3, EuclideanSpace.single]
  rw [← hpath]
  exact hcomp

lemma hasDerivAt_mkVec3_exp_neg {f : Vec3 → ℝ} {r₀ t φ₁ φ₂ : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (modelSlab3 r₀)) (hr : Real.exp (-t) < r₀) :
    HasDerivAt (fun s => f (mkVec3 (Real.exp (-s)) φ₁ φ₂))
      (-Real.exp (-t) * pderiv3 0 f (mkVec3 (Real.exp (-t)) φ₁ φ₂)) t := by
  have hd0 := hasDerivAt_mkVec3_zero (φ₁ := φ₁) (φ₂ := φ₂) hf hr
  have hexp : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hc := hd0.comp t hexp
  simpa [Function.comp_def, mul_comm] using hc

lemma pderiv3_periodic_on {f : Vec3 → ℝ} {r₀ : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (modelSlab3 r₀))
    (hper : IsPeriodicT2_3 f) (a : Fin 3)
    {r : ℝ} (hr : r < r₀) (φ₁ φ₂ : ℝ) :
    pderiv3 a f (mkVec3 r (φ₁ + 2 * Real.pi) φ₂) = pderiv3 a f (mkVec3 r φ₁ φ₂) ∧
    pderiv3 a f (mkVec3 r φ₁ (φ₂ + 2 * Real.pi)) = pderiv3 a f (mkVec3 r φ₁ φ₂) := by
  have hOpen := isOpen_modelSlab3 r₀
  have hmk_eq : ∀ w : Vec3, mkVec3 (w 0) (w 1) (w 2) = w := fun w => by
    ext b; fin_cases b <;> rfl
  constructor
  · let τ₁ : Vec3 := (2 * Real.pi) • basisVec3 1
    have hshift : ∀ w : Vec3, f (w + τ₁) = f w := fun w => by
      have hw1 : w + τ₁ = mkVec3 (w 0) (w 1 + 2 * Real.pi) (w 2) := by
        ext b; fin_cases b <;> simp [τ₁, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hw1, (hper (w 0) (w 1) (w 2)).1, hmk_eq]
    let z := mkVec3 r φ₁ φ₂
    have hz : z ∈ modelSlab3 r₀ := hr
    have hz' : z + τ₁ ∈ modelSlab3 r₀ := by
      change (z + τ₁) 0 < r₀
      simpa [z, τ₁, mkVec3, basisVec3, EuclideanSpace.single] using hr
    have hdf' : DifferentiableAt ℝ f (z + τ₁) :=
      (hf.contDiffAt (hOpen.mem_nhds hz')).differentiableAt (by simp)
    have htr : HasFDerivAt (fun w : Vec3 => w + τ₁) (ContinuousLinearMap.id ℝ Vec3) z :=
      (hasFDerivAt_id z).add_const τ₁
    have hcomp0 := hdf'.hasFDerivAt.comp z htr
    have hfun : (f ∘ fun w : Vec3 => w + τ₁) = f := funext hshift
    rw [hfun] at hcomp0
    have hfd := congr_arg (fun L => L (basisVec3 a)) hcomp0.fderiv.symm
    have hzp : z + τ₁ = mkVec3 r (φ₁ + 2 * Real.pi) φ₂ := by
      ext b; fin_cases b <;> simp [z, τ₁, mkVec3, basisVec3, EuclideanSpace.single]
    simpa [pderiv3, Coordinate.partialAlong, hzp] using hfd
  · let τ₂ : Vec3 := (2 * Real.pi) • basisVec3 2
    have hshift : ∀ w : Vec3, f (w + τ₂) = f w := fun w => by
      have hw2 : w + τ₂ = mkVec3 (w 0) (w 1) (w 2 + 2 * Real.pi) := by
        ext b; fin_cases b <;> simp [τ₂, mkVec3, basisVec3, EuclideanSpace.single]
      rw [hw2, (hper (w 0) (w 1) (w 2)).2, hmk_eq]
    let z := mkVec3 r φ₁ φ₂
    have hz : z ∈ modelSlab3 r₀ := hr
    have hz' : z + τ₂ ∈ modelSlab3 r₀ := by
      change (z + τ₂) 0 < r₀
      simpa [z, τ₂, mkVec3, basisVec3, EuclideanSpace.single] using hr
    have hdf' : DifferentiableAt ℝ f (z + τ₂) :=
      (hf.contDiffAt (hOpen.mem_nhds hz')).differentiableAt (by simp)
    have htr : HasFDerivAt (fun w : Vec3 => w + τ₂) (ContinuousLinearMap.id ℝ Vec3) z :=
      (hasFDerivAt_id z).add_const τ₂
    have hcomp0 := hdf'.hasFDerivAt.comp z htr
    have hfun : (f ∘ fun w : Vec3 => w + τ₂) = f := funext hshift
    rw [hfun] at hcomp0
    have hfd := congr_arg (fun L => L (basisVec3 a)) hcomp0.fderiv.symm
    have hzp : z + τ₂ = mkVec3 r φ₁ (φ₂ + 2 * Real.pi) := by
      ext b; fin_cases b <;> simp [z, τ₂, mkVec3, basisVec3, EuclideanSpace.single]
    simpa [pderiv3, Coordinate.partialAlong, hzp] using hfd

/-- Cutoff cylinder field `u_cut(t, φ₁, φ₂) = χ_{T₁}(t) u(e^{-t}, φ₁, φ₂)` and its analytic
time/angle derivatives on `[T₁, ∞) × ℝ²`. -/
def cylField (u : Vec3 → ℝ) (T₁ t φ₁ φ₂ : ℝ) : ℝ :=
  cylCutoff T₁ t * u (mkVec3 (Real.exp (-t)) φ₁ φ₂)

def cylFieldDt (u : Vec3 → ℝ) (T₁ t φ₁ φ₂ : ℝ) : ℝ :=
  let r := Real.exp (-t)
  let z := mkVec3 r φ₁ φ₂
  deriv (cylCutoff T₁) t * u z + cylCutoff T₁ t * (-r * pderiv3 0 u z)

def cylFieldDt2 (u : Vec3 → ℝ) (T₁ t φ₁ φ₂ : ℝ) : ℝ :=
  let r := Real.exp (-t)
  let z := mkVec3 r φ₁ φ₂
  deriv (deriv (cylCutoff T₁)) t * u z +
    2 * deriv (cylCutoff T₁) t * (-r * pderiv3 0 u z) +
    cylCutoff T₁ t * (r * pderiv3 0 u z + r ^ 2 * pderiv3 0 (pderiv3 0 u) z)

def cylFieldD1 (u : Vec3 → ℝ) (T₁ t φ₁ φ₂ : ℝ) : ℝ :=
  cylCutoff T₁ t * pderiv3 1 u (mkVec3 (Real.exp (-t)) φ₁ φ₂)

def cylFieldD2 (u : Vec3 → ℝ) (T₁ t φ₁ φ₂ : ℝ) : ℝ :=
  cylCutoff T₁ t * pderiv3 2 u (mkVec3 (Real.exp (-t)) φ₁ φ₂)

def cylFieldDtD1 (u : Vec3 → ℝ) (T₁ t φ₁ φ₂ : ℝ) : ℝ :=
  let r := Real.exp (-t)
  let z := mkVec3 r φ₁ φ₂
  deriv (cylCutoff T₁) t * pderiv3 1 u z +
    cylCutoff T₁ t * (-r * pderiv3 1 (pderiv3 0 u) z)

def cylFieldDtD2 (u : Vec3 → ℝ) (T₁ t φ₁ φ₂ : ℝ) : ℝ :=
  let r := Real.exp (-t)
  let z := mkVec3 r φ₁ φ₂
  deriv (cylCutoff T₁) t * pderiv3 2 u z +
    cylCutoff T₁ t * (-r * pderiv3 2 (pderiv3 0 u) z)

def cylFieldDij (u : Vec3 → ℝ) (T₁ : ℝ) (i j : Fin 2) (t φ₁ φ₂ : ℝ) : ℝ :=
  cylCutoff T₁ t * pderiv3 i.succ (pderiv3 j.succ u) (mkVec3 (Real.exp (-t)) φ₁ φ₂)

/-- Normalized principal cylinder wave operator applied to `cylField u T₁`:
`∂_t² u_cut - 2 H₁(t) ∂_{φ₁} ∂_t u_cut - 2 H₂(t) ∂_{φ₂} ∂_t u_cut + ∑_{i,j} G_{ij}(t) ∂_{φ_i} ∂_{φ_j} u_cut`. -/
def cylPrincipalOp (M : DegenerateHorizonModelOpData) (u : Vec3 → ℝ) (T₁ t φ₁ φ₂ : ℝ) : ℝ :=
  let r := Real.exp (-t)
  cylFieldDt2 u T₁ t φ₁ φ₂ -
    2 * ((Real.exp t * M.Ω₁ + M.b₁ r) / M.a r) * cylFieldDtD1 u T₁ t φ₁ φ₂ -
    2 * ((Real.exp t * M.Ω₂ + M.b₂ r) / M.a r) * cylFieldDtD2 u T₁ t φ₁ φ₂ +
    ∑ i : Fin 2, ∑ j : Fin 2,
      (M.γInv r i j / M.a r) * cylFieldDij u T₁ i j t φ₁ φ₂

lemma exp_neg_lt_r0_of_gt {r₀ r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ r₀ / 2)
    {t : ℝ} (ht : -Real.log r₁ - 1 / 2 < t) :
    Real.exp (-t) < r₀ := by
  have hr₀_pos : 0 < r₀ := by linarith
  have h1 : -t < Real.log r₁ + 1 / 2 := by linarith
  calc
    Real.exp (-t) < Real.exp (Real.log r₁ + 1 / 2) := Real.exp_lt_exp.mpr h1
    _ = r₁ * Real.exp (1 / 2) := by rw [Real.exp_add, Real.exp_log hr₁_pos]
    _ < (r₀ / 2) * 2 := mul_lt_mul' hr₁_half exp_half_lt_two (Real.exp_pos _).le (by linarith)
    _ = r₀ := by ring

lemma continuousOn_comp_mkVec3_exp {f : Vec3 → ℝ} {r₀ r₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ r₀ / 2)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (modelSlab3 r₀)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => f (mkVec3 (Real.exp (-p.1)) p.2.1 p.2.2))
      (Ioi (-Real.log r₁ - 1 / 2) ×ˢ (Set.univ ×ˢ Set.univ)) := by
  have hmap : Continuous fun p : ℝ × ℝ × ℝ => mkVec3 (Real.exp (-p.1)) p.2.1 p.2.2 := by
    have hsum : (fun p : ℝ × ℝ × ℝ => mkVec3 (Real.exp (-p.1)) p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ =>
          Real.exp (-p.1) • basisVec3 0 + p.2.1 • basisVec3 1 + p.2.2 • basisVec3 2 := by
      ext p b; fin_cases b <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
    rw [hsum]; fun_prop
  refine hf.continuousOn.comp hmap.continuousOn ?_
  intro p hp
  change Real.exp (-p.1) < r₀
  exact exp_neg_lt_r0_of_gt hr₁_pos hr₁_half hp.1

lemma hasDerivAt_cylField_and_Dt {u : Vec3 → ℝ} {r₀ T₁ t : ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (modelSlab3 r₀))
    (hr : Real.exp (-t) < r₀) (φ₁ φ₂ : ℝ) :
    HasDerivAt (fun s => cylField u T₁ s φ₁ φ₂) (cylFieldDt u T₁ t φ₁ φ₂) t ∧
    HasDerivAt (fun s => cylFieldDt u T₁ s φ₁ φ₂) (cylFieldDt2 u T₁ t φ₁ φ₂) t ∧
    HasDerivAt (fun x => cylField u T₁ t x φ₂) (cylFieldD1 u T₁ t φ₁ φ₂) φ₁ ∧
    HasDerivAt (fun y => cylField u T₁ t φ₁ y) (cylFieldD2 u T₁ t φ₁ φ₂) φ₂ ∧
    HasDerivAt (fun x => cylFieldDt u T₁ t x φ₂) (cylFieldDtD1 u T₁ t φ₁ φ₂) φ₁ ∧
    HasDerivAt (fun y => cylFieldDt u T₁ t φ₁ y) (cylFieldDtD2 u T₁ t φ₁ φ₂) φ₂ := by
  have hOpen := isOpen_modelSlab3 r₀
  have hu0 : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 0 u) (modelSlab3 r₀) := contDiffOn_pderiv3 hOpen hu 0
  have hχ_smooth := contDiff_cylCutoff T₁
  have hχ_d1 : HasDerivAt (cylCutoff T₁) (deriv (cylCutoff T₁) t) t :=
    (hχ_smooth.differentiable (by simp) t).hasDerivAt
  have hχ_d2 : HasDerivAt (deriv (cylCutoff T₁)) (deriv (deriv (cylCutoff T₁)) t) t :=
    ((hχ_smooth.iterate_deriv 1).differentiable (by simp) t).hasDerivAt
  have hu_t := hasDerivAt_mkVec3_exp_neg (φ₁ := φ₁) (φ₂ := φ₂) hu hr
  have hu0_t := hasDerivAt_mkVec3_exp_neg (φ₁ := φ₁) (φ₂ := φ₂) hu0 hr
  have hexp_neg : HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t := by
    have hneg_id : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t :=
      hneg_id.exp.congr_deriv (by ring)
    exact h1.neg.congr_deriv (neg_neg _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cylField cylFieldDt
    exact hχ_d1.mul hu_t
  · unfold cylFieldDt cylFieldDt2
    have hterm1 := hχ_d2.mul hu_t
    have hprod_ru0 : HasDerivAt (fun s => -Real.exp (-s) * pderiv3 0 u (mkVec3 (Real.exp (-s)) φ₁ φ₂))
        (Real.exp (-t) * pderiv3 0 u (mkVec3 (Real.exp (-t)) φ₁ φ₂) +
         (-Real.exp (-t)) * (-Real.exp (-t) * pderiv3 0 (pderiv3 0 u) (mkVec3 (Real.exp (-t)) φ₁ φ₂))) t :=
      hexp_neg.mul hu0_t
    have hterm2 := hχ_d1.mul hprod_ru0
    refine (hterm1.add hterm2).congr_deriv ?_
    dsimp only
    ring
  · unfold cylField cylFieldD1
    exact (hasDerivAt_mkVec3_one (φ₁ := φ₁) (φ₂ := φ₂) hu hr).const_mul (cylCutoff T₁ t)
  · unfold cylField cylFieldD2
    exact (hasDerivAt_mkVec3_two (φ₁ := φ₁) (φ₂ := φ₂) hu hr).const_mul (cylCutoff T₁ t)
  · unfold cylFieldDt cylFieldDtD1
    have h1 := (hasDerivAt_mkVec3_one (φ₁ := φ₁) (φ₂ := φ₂) hu hr).const_mul (deriv (cylCutoff T₁) t)
    have h2 := ((hasDerivAt_mkVec3_one (φ₁ := φ₁) (φ₂ := φ₂) hu0 hr).const_mul (-Real.exp (-t))).const_mul
      (cylCutoff T₁ t)
    exact (h1.add h2).congr_deriv (by ring)
  · unfold cylFieldDt cylFieldDtD2
    have h1 := (hasDerivAt_mkVec3_two (φ₁ := φ₁) (φ₂ := φ₂) hu hr).const_mul (deriv (cylCutoff T₁) t)
    have h2 := ((hasDerivAt_mkVec3_two (φ₁ := φ₁) (φ₂ := φ₂) hu0 hr).const_mul (-Real.exp (-t))).const_mul
      (cylCutoff T₁ t)
    exact (h1.add h2).congr_deriv (by ring)

/-- Local parametric `t`-differentiation of `torus2FourierCoeff (U t) m₁ m₂` on an open interval
`Ioo a b`. -/
lemma hasDerivAt_torus2FourierCoeff_loc {U U' : ℝ → ℝ → ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hU : ContinuousOn (fun p : ℝ × ℝ × ℝ => U p.1 p.2.1 p.2.2) (Ioo a b ×ˢ (Set.univ ×ˢ Set.univ)))
    (hU' : ContinuousOn (fun p : ℝ × ℝ × ℝ => U' p.1 p.2.1 p.2.2) (Ioo a b ×ˢ (Set.univ ×ˢ Set.univ)))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x y : ℝ, HasDerivAt (fun s => U s x y) (U' t x y) t)
    (m₁ m₂ : ℤ) :
    HasDerivAt (fun t => torus2FourierCoeff (U t) m₁ m₂)
      (torus2FourierCoeff (U' t₀) m₁ m₂) t₀ := by
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t₀ ht₀
  let r_ball := δ / 2
  have hr_pos : 0 < r_ball := half_pos hδ_pos
  have hcball_sub : Metric.closedBall t₀ r_ball ⊆ Ioo a b :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hball_sub
  have hker : ∀ m : ℤ, Continuous fun z : ℝ => fourier (-m) (z : AddCircle (2 * Real.pi)) :=
    fun m => (map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' (2 * Real.pi))
  -- Step 1: HasDerivAt of fourierRowY (U ·) m₂ x for every x ∈ ℝ:
  have hrow_deriv : ∀ t ∈ Ioo a b, ∀ x : ℝ,
      HasDerivAt (fun s => fourierRowY (U s) m₂ x) (fourierRowY (U' t) m₂ x) t := by
    intro t ht x
    obtain ⟨δ_t, hδt_pos, hbt⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
    let rt := δ_t / 2
    have hrt_pos : 0 < rt := half_pos hδt_pos
    have hcbt : Metric.closedBall t rt ⊆ Ioo a b :=
      (Metric.closedBall_subset_ball (half_lt_self hδt_pos)).trans hbt
    let F : ℝ → ℝ → ℂ := fun s y =>
      fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (U s x y : ℂ)
    let F' : ℝ → ℝ → ℂ := fun s y =>
      fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (U' s x y : ℂ)
    let Kt : Set (ℝ × ℝ) := Metric.closedBall t rt ×ˢ Set.uIcc 0 (2 * Real.pi)
    have hKt : IsCompact Kt := (isCompact_closedBall t rt).prod isCompact_uIcc
    have hF'_contK : ContinuousOn (Function.uncurry F') Kt := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => fourier (-m₂) (p.2 : AddCircle (2 * Real.pi))) Kt :=
        ((hker m₂).comp continuous_snd).continuousOn
      have h2_real : ContinuousOn (fun p : ℝ × ℝ => U' p.1 x p.2) Kt :=
        hU'.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
          fun p hp => ⟨hcbt hp.1, trivial, trivial⟩
      have h2 : ContinuousOn (fun p : ℝ × ℝ => (U' p.1 x p.2 : ℂ)) Kt :=
        Complex.continuous_ofReal.comp_continuousOn h2_real
      exact h1.mul h2
    obtain ⟨B_y, hB_y⟩ := hKt.exists_bound_of_continuousOn hF'_contK
    have hF_cont_s : ∀ s ∈ Ioo a b, Continuous (F s) := fun s hs =>
      (hker m₂).mul (Complex.continuous_ofReal.comp
        (hU.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          fun y => ⟨hs, trivial, trivial⟩))
    have hF'_cont_t : Continuous (F' t) :=
      (hker m₂).mul (Complex.continuous_ofReal.comp
        (hU'.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          fun y => ⟨ht, trivial, trivial⟩))
    have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.closedBall t rt)
      (bound := fun _ => B_y)
      (Metric.closedBall_mem_nhds t hrt_pos)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs =>
        (hF_cont_s s hs).aestronglyMeasurable)
      ((hF_cont_s t ht).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      hF'_cont_t.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y hy s hs =>
        hB_y (s, y) ⟨hs, Set.uIoc_subset_uIcc hy⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun y _ s hs =>
        ((hderiv s (hcbt hs) x y).ofReal_comp).const_mul _)).2
    have hfun : (fun s => fourierRowY (U s) m₂ x) =
        fun s => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y in (0 : ℝ)..(2 * Real.pi), F s y := by
      ext s; exact fourierRowY_eq_integral (U s) m₂ x
    rw [hfun, fourierRowY_eq_integral (U' t) m₂ x]
    exact hdom.const_mul _
  -- Step 2: Joint continuity of (s, x) ↦ fourierRowY (U' s) m₂ x on closedBall t₀ r_ball × [0, 2π]:
  have hrow'_cont : ContinuousOn
      (fun p : ℝ × ℝ => fourier (-m₁) (p.2 : AddCircle (2 * Real.pi)) * fourierRowY (U' p.1) m₂ p.2)
      (Metric.closedBall t₀ r_ball ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
    let K2 : Set (ℝ × ℝ) := Metric.closedBall t₀ r_ball ×ˢ Set.uIcc 0 (2 * Real.pi)
    have hsub_open : ContinuousOn
        (fun q : (ℝ × ℝ) × ℝ =>
          fourier (-m₂) (q.2 : AddCircle (2 * Real.pi)) * (U' q.1.1 q.1.2 q.2 : ℂ))
        ((Ioo a b ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) := by
      have h1 : ContinuousOn
          (fun q : (ℝ × ℝ) × ℝ => fourier (-m₂) (q.2 : AddCircle (2 * Real.pi)))
          ((Ioo a b ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) :=
        ((hker m₂).comp continuous_snd).continuousOn
      have h2_real : ContinuousOn
          (fun q : (ℝ × ℝ) × ℝ => U' q.1.1 q.1.2 q.2)
          ((Ioo a b ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) :=
        hU'.comp ((continuous_fst.comp continuous_fst).continuousOn.prodMk
          ((continuous_snd.comp continuous_fst).continuousOn.prodMk continuousOn_snd))
          fun q hq => ⟨hq.1.1, trivial, trivial⟩
      have h2 : ContinuousOn
          (fun q : (ℝ × ℝ) × ℝ => (U' q.1.1 q.1.2 q.2 : ℂ))
          ((Ioo a b ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) :=
        Complex.continuous_ofReal.comp_continuousOn h2_real
      exact h1.mul h2
    have hpint : ContinuousOn
        (fun p : ℝ × ℝ =>
          ∫ y in (0 : ℝ)..(2 * Real.pi),
            fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (U' p.1 p.2 y : ℂ))
        (Ioo a b ×ˢ (Set.univ : Set ℝ)) := by
      intro p hp
      have hopen_param : IsOpen (Ioo a b ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
      obtain ⟨ε_p, hεp_pos, hbp⟩ := Metric.isOpen_iff.mp hopen_param p hp
      let S_p : Set (ℝ × ℝ) := Metric.closedBall p (ε_p / 2)
      have hSp_comp : IsCompact S_p := isCompact_closedBall p (ε_p / 2)
      have hSp_sub : S_p ⊆ Ioo a b ×ˢ (Set.univ : Set ℝ) :=
        (Metric.closedBall_subset_ball (half_lt_self hεp_pos)).trans hbp
      have hSp_nhds : S_p ∈ 𝓝 p := Metric.closedBall_mem_nhds p (half_pos hεp_pos)
      have hK_prod : IsCompact (S_p ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) :=
        hSp_comp.prod isCompact_uIcc
      have hcont_K := hsub_open.mono
        (Set.prod_mono hSp_sub (Set.subset_univ (Set.uIcc (0 : ℝ) (2 * Real.pi))))
      obtain ⟨M_b, hM_b⟩ := hK_prod.exists_bound_of_continuousOn hcont_K
      have hca : ContinuousAt
          (fun q : ℝ × ℝ =>
            ∫ y in (0 : ℝ)..(2 * Real.pi),
              fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (U' q.1 q.2 y : ℂ)) p := by
        refine intervalIntegral.continuousAt_of_dominated_interval
          (μ := volume) (bound := fun _ => M_b) ?_ ?_ intervalIntegrable_const ?_
        · filter_upwards [hSp_nhds] with q hq
          have hcq : Continuous fun y : ℝ =>
              fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (U' q.1 q.2 y : ℂ) :=
            (hker m₂).mul (Complex.continuous_ofReal.comp
              (hU'.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
                fun y => ⟨(hSp_sub hq).1, trivial, trivial⟩))
          exact hcq.aestronglyMeasurable
        · filter_upwards [hSp_nhds] with q hq
          exact Filter.Eventually.of_forall fun y hy =>
            hM_b (q, y) ⟨hq, Set.uIoc_subset_uIcc hy⟩
        · refine Filter.Eventually.of_forall fun y hy => ?_
          have hcy : ContinuousOn
              (fun q : ℝ × ℝ =>
                fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (U' q.1 q.2 y : ℂ))
              (Ioo a b ×ˢ (Set.univ : Set ℝ)) :=
            hsub_open.comp (continuousOn_id.prodMk continuousOn_const)
              fun q hq => ⟨hq, trivial⟩
          exact hcy.continuousAt (hopen_param.mem_nhds hp)
      exact hca.continuousWithinAt
    have hrow_on : ContinuousOn (fun p : ℝ × ℝ => fourierRowY (U' p.1) m₂ p.2) K2 := by
      have hfeq : (fun p : ℝ × ℝ => fourierRowY (U' p.1) m₂ p.2) =
          fun p : ℝ × ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ y in (0 : ℝ)..(2 * Real.pi),
              fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (U' p.1 p.2 y : ℂ) := by
        ext p; exact fourierRowY_eq_integral (U' p.1) m₂ p.2
      rw [hfeq]
      exact continuousOn_const.mul (hpint.mono fun p hp => ⟨hcball_sub hp.1, trivial⟩)
    exact (((hker m₁).comp continuous_snd).continuousOn).mul hrow_on
  -- Step 3: Differentiate outer x-integral at t₀:
  let K2 : Set (ℝ × ℝ) := Metric.closedBall t₀ r_ball ×ˢ Set.uIcc 0 (2 * Real.pi)
  have hK2 : IsCompact K2 := (isCompact_closedBall t₀ r_ball).prod isCompact_uIcc
  obtain ⟨B_x, hB_x⟩ := hK2.exists_bound_of_continuousOn hrow'_cont
  let G_out : ℝ → ℝ → ℂ := fun s x =>
    fourier (-m₁) (x : AddCircle (2 * Real.pi)) * fourierRowY (U s) m₂ x
  let G_out' : ℝ → ℝ → ℂ := fun s x =>
    fourier (-m₁) (x : AddCircle (2 * Real.pi)) * fourierRowY (U' s) m₂ x
  have hG_cont_s : ∀ s ∈ Ioo a b, Continuous (G_out s) := fun s hs => by
    have hUs : Continuous (Function.uncurry (U s)) :=
      hU.comp_continuous (continuous_const.prodMk continuous_id)
        fun p => ⟨hs, trivial, trivial⟩
    exact (hker m₁).mul (continuous_fourierRowY hUs m₂)
  have hG'_cont_0 : Continuous (G_out' t₀) := by
    have hU'0 : Continuous (Function.uncurry (U' t₀)) :=
      hU'.comp_continuous (continuous_const.prodMk continuous_id)
        fun p => ⟨ht₀, trivial, trivial⟩
    exact (hker m₁).mul (continuous_fourierRowY hU'0 m₂)
  have hdom2 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.closedBall t₀ r_ball)
    (bound := fun _ => B_x)
    (Metric.closedBall_mem_nhds t₀ hr_pos)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) fun s hs =>
      (hG_cont_s s hs).aestronglyMeasurable)
    ((hG_cont_s t₀ ht₀).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    hG'_cont_0.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx s hs =>
      hB_x (s, x) ⟨hs, Set.uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ s hs =>
      (hrow_deriv s (hcball_sub hs) x).const_mul _)).2
  have hfc : ∀ f : ℝ → ℝ → ℝ,
      torus2FourierCoeff f m₁ m₂ =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            fourier (-m₁) (x : AddCircle (2 * Real.pi)) * fourierRowY f m₂ x := fun f => by
    unfold torus2FourierCoeff
    rw [fourierCoeffOn_eq_integral]
    simp [sub_zero, Complex.real_smul, smul_eq_mul]
  have hfun2 : (fun t => torus2FourierCoeff (U t) m₁ m₂) =
      fun t => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), G_out t x := by
    ext t; exact hfc (U t)
  rw [hfun2, hfc (U' t₀)]
  exact hdom2.const_mul _

lemma torus2FourierCoeff_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (m₁ m₂ : ℤ) :
    torus2FourierCoeff (fun x y => f x y + g x y) m₁ m₂ =
      torus2FourierCoeff f m₁ m₂ + torus2FourierCoeff g m₁ m₂ := by
  simpa using torus2FourierCoeff_linComb hf hg 1 1 m₁ m₂

lemma torus2FourierCoeff_sub {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (m₁ m₂ : ℤ) :
    torus2FourierCoeff (fun x y => f x y - g x y) m₁ m₂ =
      torus2FourierCoeff f m₁ m₂ - torus2FourierCoeff g m₁ m₂ := by
  simpa [sub_eq_add_neg] using torus2FourierCoeff_linComb hf hg 1 (-1) m₁ m₂

lemma torus2FourierCoeff_const_mul {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (c : ℝ) (m₁ m₂ : ℤ) :
    torus2FourierCoeff (fun x y => c * f x y) m₁ m₂ =
      (c : ℂ) * torus2FourierCoeff f m₁ m₂ := by
  have h := torus2FourierCoeff_linComb hf hf c 0 m₁ m₂
  simpa using h

/-- Fourier transform of `cylPrincipalOp M u T₁ t` at mode `(m₁, m₂)` equals
`û_m''(t) - 2 i D_m(t) û_m'(t) - Q_m(t) û_m(t)`. -/
lemma torus2FourierCoeff_cylPrincipalOp (M : DegenerateHorizonModelOpData)
    {u : Vec3 → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (modelSlab3 M.r₀))
    (hperu : IsPeriodicT2_3 u)
    {T₁ t : ℝ} (hr : Real.exp (-t) < M.r₀)
    (m₁ m₂ : ℤ) :
    torus2FourierCoeff (cylPrincipalOp M u T₁ t) m₁ m₂ =
      torus2FourierCoeff (cylFieldDt2 u T₁ t) m₁ m₂ -
      2 * Complex.I * (M.cylDrift m₁ m₂ t : ℂ) *
        torus2FourierCoeff (cylFieldDt u T₁ t) m₁ m₂ -
      (M.cylQuad m₁ m₂ t : ℂ) *
        torus2FourierCoeff (cylField u T₁ t) m₁ m₂ := by
  set r := Real.exp (-t)
  have hOpen := isOpen_modelSlab3 M.r₀
  have hu0 := contDiffOn_pderiv3 hOpen hu 0
  have hu00 := contDiffOn_pderiv3 hOpen hu0 0
  have hu1 := contDiffOn_pderiv3 hOpen hu 1
  have hu2 := contDiffOn_pderiv3 hOpen hu 2
  have hu10 := contDiffOn_pderiv3 hOpen hu0 1
  have hu20 := contDiffOn_pderiv3 hOpen hu0 2
  have huij : ∀ i j : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 i.succ (pderiv3 j.succ u)) (modelSlab3 M.r₀) :=
    fun i j => contDiffOn_pderiv3 hOpen (contDiffOn_pderiv3 hOpen hu j.succ) i.succ
  have hmk_cont : Continuous fun p : ℝ × ℝ => mkVec3 r p.1 p.2 := by
    have hsum : (fun p : ℝ × ℝ => mkVec3 r p.1 p.2) =
        fun p : ℝ × ℝ => r • basisVec3 0 + p.1 • basisVec3 1 + p.2 • basisVec3 2 := by
      ext p b; fin_cases b <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
    rw [hsum]; fun_prop
  have hcomp_cont : ∀ {g : Vec3 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) g (modelSlab3 M.r₀) →
      Continuous (fun p : ℝ × ℝ => g (mkVec3 r p.1 p.2)) := fun hg =>
    hg.continuousOn.comp_continuous hmk_cont fun _ => hr
  have hc_u : Continuous (Function.uncurry (cylField u T₁ t)) :=
    continuous_const.mul (hcomp_cont hu)
  have hc_dt : Continuous (Function.uncurry (cylFieldDt u T₁ t)) :=
    (continuous_const.mul (hcomp_cont hu)).add
      (continuous_const.mul (continuous_const.mul (hcomp_cont hu0)))
  have hc_dt2 : Continuous (Function.uncurry (cylFieldDt2 u T₁ t)) :=
    ((continuous_const.mul (hcomp_cont hu)).add
      (continuous_const.mul (continuous_const.mul (hcomp_cont hu0)))).add
      (continuous_const.mul ((continuous_const.mul (hcomp_cont hu0)).add
        (continuous_const.mul (hcomp_cont hu00))))
  have hc_d1 : Continuous (Function.uncurry (cylFieldD1 u T₁ t)) :=
    continuous_const.mul (hcomp_cont hu1)
  have hc_d2 : Continuous (Function.uncurry (cylFieldD2 u T₁ t)) :=
    continuous_const.mul (hcomp_cont hu2)
  have hc_dtd1 : Continuous (Function.uncurry (cylFieldDtD1 u T₁ t)) :=
    (continuous_const.mul (hcomp_cont hu1)).add
      (continuous_const.mul (continuous_const.mul (hcomp_cont hu10)))
  have hc_dtd2 : Continuous (Function.uncurry (cylFieldDtD2 u T₁ t)) :=
    (continuous_const.mul (hcomp_cont hu2)).add
      (continuous_const.mul (continuous_const.mul (hcomp_cont hu20)))
  have hc_dij : ∀ i j : Fin 2, Continuous (Function.uncurry (cylFieldDij u T₁ i j t)) :=
    fun i j => continuous_const.mul (hcomp_cont (huij i j))
  -- Fourier derivative identities on [0, 2π]²:
  have hper0 : ∀ x y : ℝ,
      pderiv3 0 u (mkVec3 r (x + 2 * Real.pi) y) = pderiv3 0 u (mkVec3 r x y) ∧
      pderiv3 0 u (mkVec3 r x (y + 2 * Real.pi)) = pderiv3 0 u (mkVec3 r x y) :=
    fun x y => pderiv3_periodic_on hu hperu 0 hr x y
  have hper_dt1 : ∀ y : ℝ, cylFieldDt u T₁ t (2 * Real.pi) y = cylFieldDt u T₁ t 0 y := by
    intro y; unfold cylFieldDt
    have h1 := (hperu r 0 y).1; have h2 := (hper0 0 y).1
    rw [zero_add] at h1 h2; simp [r, h1, h2]
  have hper_dt2 : ∀ x : ℝ, cylFieldDt u T₁ t x (2 * Real.pi) = cylFieldDt u T₁ t x 0 := by
    intro x; unfold cylFieldDt
    have h1 := (hperu r x 0).2; have h2 := (hper0 x 0).2
    rw [zero_add] at h1 h2; simp [r, h1, h2]
  have hfd_dtd1 : torus2FourierCoeff (cylFieldDtD1 u T₁ t) m₁ m₂ =
      (Complex.I * (m₁ : ℂ)) * torus2FourierCoeff (cylFieldDt u T₁ t) m₁ m₂ :=
    torus2FourierCoeff_deriv1 hc_dt hc_dtd1
      (fun x y => (hasDerivAt_cylField_and_Dt hu hr x y).2.2.2.2.1) hper_dt1 m₁ m₂
  have hfd_dtd2 : torus2FourierCoeff (cylFieldDtD2 u T₁ t) m₁ m₂ =
      (Complex.I * (m₂ : ℂ)) * torus2FourierCoeff (cylFieldDt u T₁ t) m₁ m₂ :=
    torus2FourierCoeff_deriv2 hc_dtd2
      (fun x y => (hasDerivAt_cylField_and_Dt hu hr x y).2.2.2.2.2) hper_dt2 m₁ m₂
  have hper_u1 : ∀ y : ℝ, cylField u T₁ t (2 * Real.pi) y = cylField u T₁ t 0 y := by
    intro y; unfold cylField; have h1 := (hperu r 0 y).1; rw [zero_add] at h1; simp [r, h1]
  have hper_u2 : ∀ x : ℝ, cylField u T₁ t x (2 * Real.pi) = cylField u T₁ t x 0 := by
    intro x; unfold cylField; have h1 := (hperu r x 0).2; rw [zero_add] at h1; simp [r, h1]
  have hfd_d1 : torus2FourierCoeff (cylFieldD1 u T₁ t) m₁ m₂ =
      (Complex.I * (m₁ : ℂ)) * torus2FourierCoeff (cylField u T₁ t) m₁ m₂ :=
    torus2FourierCoeff_deriv1 hc_u hc_d1
      (fun x y => (hasDerivAt_cylField_and_Dt hu hr x y).2.2.1) hper_u1 m₁ m₂
  have hfd_d2 : torus2FourierCoeff (cylFieldD2 u T₁ t) m₁ m₂ =
      (Complex.I * (m₂ : ℂ)) * torus2FourierCoeff (cylField u T₁ t) m₁ m₂ :=
    torus2FourierCoeff_deriv2 hc_d2
      (fun x y => (hasDerivAt_cylField_and_Dt hu hr x y).2.2.2.1) hper_u2 m₁ m₂
  let mv : Fin 2 → ℝ := ![(m₁ : ℝ), (m₂ : ℝ)]
  have hfd_dij : ∀ i j : Fin 2,
      torus2FourierCoeff (cylFieldDij u T₁ i j t) m₁ m₂ =
        -((mv i * mv j : ℝ) : ℂ) * torus2FourierCoeff (cylField u T₁ t) m₁ m₂ := by
    intro i j
    fin_cases j <;> fin_cases i
    · change torus2FourierCoeff (cylFieldDij u T₁ 0 0 t) m₁ m₂ =
        -((mv 0 * mv 0 : ℝ) : ℂ) * torus2FourierCoeff (cylField u T₁ t) m₁ m₂
      have hpj : ∀ x y : ℝ,
          pderiv3 1 u (mkVec3 r (x + 2 * Real.pi) y) = pderiv3 1 u (mkVec3 r x y) ∧
          pderiv3 1 u (mkVec3 r x (y + 2 * Real.pi)) = pderiv3 1 u (mkVec3 r x y) :=
        fun x y => pderiv3_periodic_on hu hperu 1 hr x y
      have h1 := torus2FourierCoeff_deriv1 hc_d1 (hc_dij 0 0)
        (fun x y => (hasDerivAt_mkVec3_one hu1 hr).const_mul (cylCutoff T₁ t))
        (fun y => by unfold cylFieldD1; have h := (hpj 0 y).1; rw [zero_add] at h; simp [r, h])
        m₁ m₂
      rw [h1, hfd_d1]; simp only [Matrix.cons_val_zero, mv]; push_cast
      linear_combination ((m₁ : ℂ) ^ 2 * torus2FourierCoeff (cylField u T₁ t) m₁ m₂) * Complex.I_sq
    · change torus2FourierCoeff (cylFieldDij u T₁ 1 0 t) m₁ m₂ =
        -((mv 1 * mv 0 : ℝ) : ℂ) * torus2FourierCoeff (cylField u T₁ t) m₁ m₂
      have hpj : ∀ x y : ℝ,
          pderiv3 1 u (mkVec3 r (x + 2 * Real.pi) y) = pderiv3 1 u (mkVec3 r x y) ∧
          pderiv3 1 u (mkVec3 r x (y + 2 * Real.pi)) = pderiv3 1 u (mkVec3 r x y) :=
        fun x y => pderiv3_periodic_on hu hperu 1 hr x y
      have h1 := torus2FourierCoeff_deriv2 (v := cylFieldD1 u T₁ t) (hc_dij 1 0)
        (fun x y => (hasDerivAt_mkVec3_two hu1 hr).const_mul (cylCutoff T₁ t))
        (fun x => by unfold cylFieldD1; have h := (hpj x 0).2; rw [zero_add] at h; simp [r, h])
        m₁ m₂
      rw [h1, hfd_d1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mv]; push_cast
      linear_combination ((m₂ : ℂ) * (m₁ : ℂ) * torus2FourierCoeff (cylField u T₁ t) m₁ m₂) * Complex.I_sq
    · change torus2FourierCoeff (cylFieldDij u T₁ 0 1 t) m₁ m₂ =
        -((mv 0 * mv 1 : ℝ) : ℂ) * torus2FourierCoeff (cylField u T₁ t) m₁ m₂
      have hpj : ∀ x y : ℝ,
          pderiv3 2 u (mkVec3 r (x + 2 * Real.pi) y) = pderiv3 2 u (mkVec3 r x y) ∧
          pderiv3 2 u (mkVec3 r x (y + 2 * Real.pi)) = pderiv3 2 u (mkVec3 r x y) :=
        fun x y => pderiv3_periodic_on hu hperu 2 hr x y
      have h1 := torus2FourierCoeff_deriv1 hc_d2 (hc_dij 0 1)
        (fun x y => (hasDerivAt_mkVec3_one hu2 hr).const_mul (cylCutoff T₁ t))
        (fun y => by unfold cylFieldD2; have h := (hpj 0 y).1; rw [zero_add] at h; simp [r, h])
        m₁ m₂
      rw [h1, hfd_d2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mv]; push_cast
      linear_combination ((m₁ : ℂ) * (m₂ : ℂ) * torus2FourierCoeff (cylField u T₁ t) m₁ m₂) * Complex.I_sq
    · change torus2FourierCoeff (cylFieldDij u T₁ 1 1 t) m₁ m₂ =
        -((mv 1 * mv 1 : ℝ) : ℂ) * torus2FourierCoeff (cylField u T₁ t) m₁ m₂
      have hpj : ∀ x y : ℝ,
          pderiv3 2 u (mkVec3 r (x + 2 * Real.pi) y) = pderiv3 2 u (mkVec3 r x y) ∧
          pderiv3 2 u (mkVec3 r x (y + 2 * Real.pi)) = pderiv3 2 u (mkVec3 r x y) :=
        fun x y => pderiv3_periodic_on hu hperu 2 hr x y
      have h1 := torus2FourierCoeff_deriv2 (v := cylFieldD2 u T₁ t) (hc_dij 1 1)
        (fun x y => (hasDerivAt_mkVec3_two hu2 hr).const_mul (cylCutoff T₁ t))
        (fun x => by unfold cylFieldD2; have h := (hpj x 0).2; rw [zero_add] at h; simp [r, h])
        m₁ m₂
      rw [h1, hfd_d2]; simp only [Matrix.cons_val_one, mv]; push_cast
      linear_combination ((m₂ : ℂ) ^ 2 * torus2FourierCoeff (cylField u T₁ t) m₁ m₂) * Complex.I_sq
  -- Expand cylPrincipalOp into its 6 additive pieces:
  let fA1 : ℝ → ℝ → ℝ := fun x y =>
    (2 * ((Real.exp t * M.Ω₁ + M.b₁ r) / M.a r)) * cylFieldDtD1 u T₁ t x y
  let fA2 : ℝ → ℝ → ℝ := fun x y =>
    (2 * ((Real.exp t * M.Ω₂ + M.b₂ r) / M.a r)) * cylFieldDtD2 u T₁ t x y
  let fG : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun i j x y =>
    (M.γInv r i j / M.a r) * cylFieldDij u T₁ i j t x y
  have hpop_eq : cylPrincipalOp M u T₁ t = fun x y =>
      ((cylFieldDt2 u T₁ t x y - fA1 x y) - fA2 x y) +
      ((fG 0 0 x y + fG 0 1 x y) + (fG 1 0 x y + fG 1 1 x y)) := by
    ext x y
    unfold cylPrincipalOp
    simp only [Fin.sum_univ_two]
    change _ = ((cylFieldDt2 u T₁ t x y -
        (2 * ((Real.exp t * M.Ω₁ + M.b₁ r) / M.a r)) * cylFieldDtD1 u T₁ t x y) -
        (2 * ((Real.exp t * M.Ω₂ + M.b₂ r) / M.a r)) * cylFieldDtD2 u T₁ t x y) +
      (((M.γInv r 0 0 / M.a r) * cylFieldDij u T₁ 0 0 t x y +
        (M.γInv r 0 1 / M.a r) * cylFieldDij u T₁ 0 1 t x y) +
       ((M.γInv r 1 0 / M.a r) * cylFieldDij u T₁ 1 0 t x y +
        (M.γInv r 1 1 / M.a r) * cylFieldDij u T₁ 1 1 t x y))
    ring
  rw [hpop_eq]
  have hc_A1 : Continuous (Function.uncurry fA1) := continuous_const.mul hc_dtd1
  have hc_A2 : Continuous (Function.uncurry fA2) := continuous_const.mul hc_dtd2
  have hc_G : ∀ i j : Fin 2, Continuous (Function.uncurry (fG i j)) :=
    fun i j => continuous_const.mul (hc_dij i j)
  have hc_sub1 : Continuous (Function.uncurry fun x y => cylFieldDt2 u T₁ t x y - fA1 x y) :=
    hc_dt2.sub hc_A1
  have hc_sub2 : Continuous (Function.uncurry fun x y =>
      (cylFieldDt2 u T₁ t x y - fA1 x y) - fA2 x y) :=
    hc_sub1.sub hc_A2
  have hc_G0 : Continuous (Function.uncurry fun x y => fG 0 0 x y + fG 0 1 x y) :=
    (hc_G 0 0).add (hc_G 0 1)
  have hc_G1 : Continuous (Function.uncurry fun x y => fG 1 0 x y + fG 1 1 x y) :=
    (hc_G 1 0).add (hc_G 1 1)
  have hc_G01 : Continuous (Function.uncurry fun x y =>
      (fG 0 0 x y + fG 0 1 x y) + (fG 1 0 x y + fG 1 1 x y)) :=
    hc_G0.add hc_G1
  rw [torus2FourierCoeff_add hc_sub2 hc_G01,
      torus2FourierCoeff_sub hc_sub1 hc_A2,
      torus2FourierCoeff_sub hc_dt2 hc_A1,
      torus2FourierCoeff_const_mul hc_dtd1,
      torus2FourierCoeff_const_mul hc_dtd2,
      torus2FourierCoeff_add hc_G0 hc_G1,
      torus2FourierCoeff_add (hc_G 0 0) (hc_G 0 1),
      torus2FourierCoeff_add (hc_G 1 0) (hc_G 1 1),
      torus2FourierCoeff_const_mul (hc_dij 0 0),
      torus2FourierCoeff_const_mul (hc_dij 0 1),
      torus2FourierCoeff_const_mul (hc_dij 1 0),
      torus2FourierCoeff_const_mul (hc_dij 1 1),
      hfd_dtd1, hfd_dtd2, hfd_dij 0 0, hfd_dij 0 1, hfd_dij 1 0, hfd_dij 1 1]
  unfold DegenerateHorizonModelOpData.cylDrift DegenerateHorizonModelOpData.cylQuad
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mv]
  push_cast
  ring

/-- On `t ≥ T₁ + 1` (where `cylCutoff T₁ ≡ 1` in a neighborhood of `t`), the PDE
`(P₀ + V₀ r ∂_r + V₁ ∂_{φ₁} + V₂ ∂_{φ₂} + W) u = 0` becomes an exact pointwise lower-order
representation of `cylPrincipalOp M u T₁ t φ₁ φ₂`. -/
lemma cylPrincipalOp_eq_lowerOrder_of_ge (M : DegenerateHorizonModelOpData)
    {V₀ V₁ V₂ W u : Vec3 → ℝ} {T₁ t : ℝ}
    (ht : T₁ + 1 ≤ t) (hr : Real.exp (-t) < M.r₀) (ha_ne : M.a (Real.exp (-t)) ≠ 0)
    (hpde : ∀ z ∈ modelPosSlab3 M.r₀,
      M.applyP0 u z + V₀ z * (z 0) * pderiv3 0 u z +
        V₁ z * pderiv3 1 u z + V₂ z * pderiv3 2 u z + W z * u z = 0)
    (φ₁ φ₂ : ℝ) :
    cylPrincipalOp M u T₁ t φ₁ φ₂ =
      -((M.a (Real.exp (-t)) - M.c₀ (Real.exp (-t)) - V₀ (mkVec3 (Real.exp (-t)) φ₁ φ₂)) /
          M.a (Real.exp (-t))) * cylFieldDt u T₁ t φ₁ φ₂ -
      (V₁ (mkVec3 (Real.exp (-t)) φ₁ φ₂) / M.a (Real.exp (-t))) * cylFieldD1 u T₁ t φ₁ φ₂ -
      (V₂ (mkVec3 (Real.exp (-t)) φ₁ φ₂) / M.a (Real.exp (-t))) * cylFieldD2 u T₁ t φ₁ φ₂ -
      (W (mkVec3 (Real.exp (-t)) φ₁ φ₂) / M.a (Real.exp (-t))) * cylField u T₁ t φ₁ φ₂ := by
  have hev1 : cylCutoff T₁ =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    cylCutoff_eventually_one (by linarith)
  have hχ : cylCutoff T₁ t = 1 := hev1.eq_of_nhds
  have hd1_ev : deriv (cylCutoff T₁) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    simpa [deriv_const'] using hev1.deriv
  have hd1 : deriv (cylCutoff T₁) t = 0 := hd1_ev.eq_of_nhds
  have hd2 : deriv (deriv (cylCutoff T₁)) t = 0 := by
    simpa [deriv_const'] using hd1_ev.deriv.eq_of_nhds
  have hr_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hz_pos : mkVec3 (Real.exp (-t)) φ₁ φ₂ ∈ modelPosSlab3 M.r₀ := ⟨hr_pos, hr⟩
  have hp := hpde (mkVec3 (Real.exp (-t)) φ₁ φ₂) hz_pos
  have hz0 : (mkVec3 (Real.exp (-t)) φ₁ φ₂) 0 = Real.exp (-t) := by simp [mkVec3]
  rw [hz0] at hp
  unfold DegenerateHorizonModelOpData.applyP0 at hp
  rw [hz0] at hp
  simp only [Fin.sum_univ_two] at hp
  have hexp_prod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold cylPrincipalOp cylFieldDt2 cylFieldDtD1 cylFieldDtD2 cylFieldDij
    cylFieldDt cylFieldD1 cylFieldD2 cylField
  simp only [Fin.sum_univ_two, hχ, hd1, hd2, zero_mul, one_mul, zero_add]
  apply mul_left_cancel₀ ha_ne
  field_simp [ha_ne]
  linear_combination hp +
    (2 * M.Ω₁ * pderiv3 1 (pderiv3 0 u) (mkVec3 (Real.exp (-t)) φ₁ φ₂) +
     2 * M.Ω₂ * pderiv3 2 (pderiv3 0 u) (mkVec3 (Real.exp (-t)) φ₁ φ₂)) * hexp_prod

/-! ### 5. Unified Mode Carleman Differential Inequality & Record-Jump Parameter Choice -/

/-- Zero-mode (`m = (0, 0)`) 1D Carleman boundary flux `l (e^Ψ y')² + (1 / 2) l³ (e^Ψ y)²`. -/
def zeroModeCarlemanFlux (Ψ l y yp : ℝ → ℝ) (t : ℝ) : ℝ :=
  l t * (Real.exp (Ψ t) * yp t) ^ 2 + (1 / 2 : ℝ) * (l t) ^ 3 * (Real.exp (Ψ t) * y t) ^ 2

/-- **Global `m = (0, 0)` Carleman Positivity Identity**:
valid everywhere on `ℝ` across exponential, quartic-transition, and constant-plateau zones alike
since `l > 0` and `l' ≥ 0` globally. -/
lemma zero_mode_carleman_hasDerivAt {Ψ l y yp : ℝ → ℝ} {lp ypp t : ℝ}
    (hΨ : HasDerivAt Ψ (l t) t)
    (hl : HasDerivAt l lp t)
    (hy : HasDerivAt y (yp t) t)
    (hyp : HasDerivAt yp ypp t)
    (hlp_nn : 0 ≤ lp) :
    let E := Real.exp (Ψ t)
    let z := E * yp t
    let v := E * y t
    let flux' :=
      (lp + 2 * (l t) ^ 2) * z ^ 2 + 2 * l t * z * (E * ypp) +
      ((3 / 2 : ℝ) * (l t) ^ 2 * lp + (l t) ^ 4) * v ^ 2 + (l t) ^ 3 * v * z
    HasDerivAt (zeroModeCarlemanFlux Ψ l y yp) flux' t ∧
    (1 / 2 : ℝ) * (l t) ^ 2 * z ^ 2 + (1 / 2 : ℝ) * (l t) ^ 4 * v ^ 2 ≤
      (E * ypp) ^ 2 + flux' := by
  intro E z v flux'
  have hE : HasDerivAt (fun s => Real.exp (Ψ s)) (E * l t) t := by
    simpa [E, mul_comm] using hΨ.exp
  have hz : HasDerivAt (fun s => Real.exp (Ψ s) * yp s) (l t * z + E * ypp) t := by
    convert hE.mul hyp using 1
    dsimp [E, z]; ring
  have hv : HasDerivAt (fun s => Real.exp (Ψ s) * y s) (l t * v + z) t := by
    convert hE.mul hy using 1
    dsimp [E, z, v]; ring
  have hz2 : HasDerivAt (fun s => (Real.exp (Ψ s) * yp s) ^ 2)
      (2 * z * (l t * z + E * ypp)) t := by
    convert hz.pow 2 using 1
    dsimp [z]; ring
  have hv2 : HasDerivAt (fun s => (Real.exp (Ψ s) * y s) ^ 2)
      (2 * v * (l t * v + z)) t := by
    convert hv.pow 2 using 1
    dsimp [v]; ring
  have hl3 : HasDerivAt (fun s => (1 / 2 : ℝ) * (l s) ^ 3) ((3 / 2 : ℝ) * (l t) ^ 2 * lp) t := by
    convert (hl.pow 3).const_mul (1 / 2 : ℝ) using 1
    push_cast; ring
  refine ⟨?_, ?_⟩
  · unfold zeroModeCarlemanFlux
    convert (hl.mul hz2).add (hl3.mul hv2) using 1
    dsimp [flux', z, v]; ring
  · have hid :
        (E * ypp) ^ 2 + flux' -
          ((1 / 2 : ℝ) * (l t) ^ 2 * z ^ 2 + (1 / 2 : ℝ) * (l t) ^ 4 * v ^ 2) =
        (E * ypp + l t * z) ^ 2 + lp * z ^ 2 + (3 / 2 : ℝ) * (l t) ^ 2 * lp * v ^ 2 +
          (1 / 2 : ℝ) * (l t) ^ 2 * (z + l t * v) ^ 2 := by
      dsimp [flux']; ring
    have hnn1 : 0 ≤ (E * ypp + l t * z) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ lp * z ^ 2 := mul_nonneg hlp_nn (sq_nonneg _)
    have hnn3 : 0 ≤ (3 / 2 : ℝ) * (l t) ^ 2 * lp * v ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlp_nn) (sq_nonneg _)
    have hnn4 : 0 ≤ (1 / 2 : ℝ) * (l t) ^ 2 * (z + l t * v) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    linarith only [hid, hnn1, hnn2, hnn3, hnn4]

/-- Modified real 1D nonzero-mode Carleman boundary flux absorbing `-δ l v A` as a pure derivative:
`saturatedCarlemanFlux l lp D Q δ v vp t - δ (l t)² (v t)²`. -/
def modCarlemanFlux (l lp D Q : ℝ → ℝ) (δ : ℝ) (v vp : ℝ → ℝ) (t : ℝ) : ℝ :=
  saturatedCarlemanFlux l lp D Q δ v vp t - δ * (l t) ^ 2 * (v t) ^ 2

/-- **Real 1D Nonzero-Mode Saturated Carleman Coercivity Across All Zones**:
unifies exponential (`t ≤ T_sat`, `l' = κ l`), quartic transition (`T_sat < t ≤ T_sat + 1`),
and plateau (`t > T_sat + 1`) zones whenever `12 δ Λ² ≤ c_D' D² + c_Q' Q` on `t > T_sat`. -/
lemma nonzero_mode_real_carleman_hasDerivAt
    {l lp D Q v vp : ℝ → ℝ} {lpp Dp Qp vpp δ κ c_3 c_D' c_Q' Λ T_sat t : ℝ}
    (hl : HasDerivAt l (lp t) t)
    (hlp : HasDerivAt lp lpp t)
    (hD : HasDerivAt D Dp t)
    (hQ : HasDerivAt Q Qp t)
    (hv : HasDerivAt v (vp t) t)
    (hvp : HasDerivAt vp vpp t)
    (hδ_pos : 0 < δ) (hδ_lt2 : δ < 2)
    (hc3_pos : 0 < c_3) (hc3_le1 : c_3 ≤ 4 * κ - δ) (hc3_le2 : c_3 ≤ δ / 2)
    (hl_pos : 0 < l t) (hlp_nn : 0 ≤ lp t) (hlp_le : lp t ≤ 2 * l t)
    (hlpp_le : |lpp| ≤ 4 * l t)
    (hexp_zone : t ≤ T_sat → lp t = κ * l t)
    (hplat_zone : T_sat < t → l t ≤ 2 * Λ ∧ 12 * δ * Λ ^ 2 ≤ c_D' * (D t) ^ 2 + c_Q' * Q t)
    (hDQ_nn : 0 ≤ c_D' * (D t) ^ 2 + c_Q' * Q t)
    (hbulk_coerc : c_D' * (D t) ^ 2 + c_Q' * Q t ≤
      δ * (Q t - (D t) ^ 2) + 2 * (2 * D t * Dp - Qp))
    (hl_ge1 : 1 ≤ l t)
    (hl_ge20 : 20 / c_3 ≤ l t)
    (hl_ge288 : 288 / (δ * c_3) ≤ l t) :
    let W_eff : ℝ := (l t) ^ 2 + (D t) ^ 2 - Q t
    let S_op : ℝ := vpp + W_eff * v t
    let A_op : ℝ := -2 * l t * vp t - lp t * v t
    ∃ modFlux' : ℝ,
      HasDerivAt (modCarlemanFlux l lp D Q δ v vp) modFlux' t ∧
      (δ / 2) * l t * (vp t) ^ 2 + (c_3 / 2) * (l t) ^ 3 * (v t) ^ 2 +
        (1 / 2 : ℝ) * l t * (c_D' * (D t) ^ 2 + c_Q' * Q t) * (v t) ^ 2 ≤
        3 * (S_op + A_op) ^ 2 + modFlux' := by
  intro W_eff S_op A_op
  obtain ⟨hflux_d, hcomm_id⟩ := saturated_carleman_commutator_hasDerivAt (δ := δ)
    hl hlp hD hQ hv hvp
  have hl2_d : HasDerivAt (fun s => (l s) ^ 2) (2 * l t * lp t) t := by
    convert hl.pow 2 using 1; ring
  have hv2_d : HasDerivAt (fun s => (v s) ^ 2) (2 * v t * vp t) t := by
    convert hv.pow 2 using 1; ring
  have hextra_d : HasDerivAt (fun s => δ * (l s) ^ 2 * (v s) ^ 2)
      (2 * δ * l t * lp t * (v t) ^ 2 + 2 * δ * (l t) ^ 2 * v t * vp t) t := by
    have h1 := (hl2_d.const_mul δ).mul hv2_d
    have hfun : (fun s => δ * (l s) ^ 2 * (v s) ^ 2) =
        fun s => (δ * (l s) ^ 2) * (v s) ^ 2 := by ext s; ring
    rw [hfun]
    exact h1.congr_deriv (by ring)
  refine ⟨_, hflux_d.sub hextra_d, ?_⟩
  -- Zone-independent lower bound on (4 lp - δ l) l² + l [δ (Q - D²) + 2(2 D D' - Q')]:
  have hzone_lb :
      c_3 * (l t) ^ 3 + (1 / 2 : ℝ) * l t * (c_D' * (D t) ^ 2 + c_Q' * Q t) ≤
        (4 * lp t - δ * l t) * (l t) ^ 2 +
          l t * (δ * (Q t - (D t) ^ 2) + 2 * (2 * D t * Dp - Qp)) := by
    have hbulk_l :
        l t * (c_D' * (D t) ^ 2 + c_Q' * Q t) ≤
          l t * (δ * (Q t - (D t) ^ 2) + 2 * (2 * D t * Dp - Qp)) :=
      mul_le_mul_of_nonneg_left hbulk_coerc hl_pos.le
    by_cases ht_le : t ≤ T_sat
    · have hlp_eq := hexp_zone ht_le
      have h1 : c_3 * (l t) ^ 3 ≤ (4 * lp t - δ * l t) * (l t) ^ 2 := by
        rw [hlp_eq]
        have hrew : (4 * (κ * l t) - δ * l t) * (l t) ^ 2 = (4 * κ - δ) * (l t) ^ 3 := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hc3_le1 (pow_nonneg hl_pos.le 3)
      have h2 : (1 / 2 : ℝ) * l t * (c_D' * (D t) ^ 2 + c_Q' * Q t) ≤
          l t * (c_D' * (D t) ^ 2 + c_Q' * Q t) := by
        have hp : 0 ≤ l t * (c_D' * (D t) ^ 2 + c_Q' * Q t) := mul_nonneg hl_pos.le hDQ_nn
        linarith only [hp]
      linarith only [h1, h2, hbulk_l]
    · obtain ⟨hl_le2Λ, h12⟩ := hplat_zone (not_le.mp ht_le)
      have hl2_le : (l t) ^ 2 ≤ 4 * Λ ^ 2 := by
        have h1 : (l t) ^ 2 ≤ (2 * Λ) ^ 2 := pow_le_pow_left₀ hl_pos.le hl_le2Λ 2
        linarith only [h1]
      have hhalf_ge : (δ + c_3) * (l t) ^ 2 ≤ (1 / 2 : ℝ) * (c_D' * (D t) ^ 2 + c_Q' * Q t) := by
        have h1 : (δ + c_3) * (l t) ^ 2 ≤ (3 / 2 : ℝ) * δ * (l t) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hc3_le2]) (sq_nonneg _)
        have h2 : (3 / 2 : ℝ) * δ * (l t) ^ 2 ≤ 6 * δ * Λ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hl2_le (by linarith only [hδ_pos] : 0 ≤ (3 / 2 : ℝ) * δ)
          linarith only [hm]
        linarith only [h1, h2, h12]
      have hmul_l := mul_le_mul_of_nonneg_left hhalf_ge hl_pos.le
      have h4lp_nn : 0 ≤ 4 * lp t * (l t) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hlp_nn) (sq_nonneg _)
      have hrew : l t * ((δ + c_3) * (l t) ^ 2) = δ * (l t) ^ 3 + c_3 * (l t) ^ 3 := by ring
      rw [hrew] at hmul_l
      have hrew2 : (4 * lp t - δ * l t) * (l t) ^ 2 = 4 * lp t * (l t) ^ 2 - δ * (l t) ^ 3 := by ring
      rw [hrew2]
      have hrew3 : l t * ((1 / 2 : ℝ) * (c_D' * (D t) ^ 2 + c_Q' * Q t)) =
          (1 / 2 : ℝ) * l t * (c_D' * (D t) ^ 2 + c_Q' * Q t) := by ring
      rw [hrew3] at hmul_l
      linarith only [hmul_l, h4lp_nn, hbulk_l]
  -- Multiply zone_lb by (v t)² ≥ 0:
  have hzone_v2 :
      c_3 * (l t) ^ 3 * (v t) ^ 2 +
          (1 / 2 : ℝ) * l t * (c_D' * (D t) ^ 2 + c_Q' * Q t) * (v t) ^ 2 ≤
        (4 * lp t - δ * l t) * (l t) ^ 2 * (v t) ^ 2 +
          l t * (δ * (Q t - (D t) ^ 2) + 2 * (2 * D t * Dp - Qp)) * (v t) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hzone_lb (sq_nonneg (v t))
    linarith only [hm]
  -- Identity rewriting (S + A)² - δ l v S + flux' in terms of 3(S + A)² + modFlux':
  set F_op := S_op + A_op
  have hF_bound :
      F_op ^ 2 - δ * l t * v t * S_op +
          (2 * δ * l t * lp t * (v t) ^ 2 + 2 * δ * (l t) ^ 2 * v t * vp t) ≤
        3 * F_op ^ 2 + ((δ ^ 2 / 8) * (l t) ^ 2 + δ * l t * lp t) * (v t) ^ 2 := by
    have hsq : 0 ≤ 2 * (F_op + (δ / 4) * l t * v t) ^ 2 := by positivity
    have hid :
        3 * F_op ^ 2 + ((δ ^ 2 / 8) * (l t) ^ 2 + δ * l t * lp t) * (v t) ^ 2 -
          (F_op ^ 2 - δ * l t * v t * S_op +
            (2 * δ * l t * lp t * (v t) ^ 2 + 2 * δ * (l t) ^ 2 * v t * vp t)) =
        2 * (F_op + (δ / 4) * l t * v t) ^ 2 := by
      dsimp [F_op, A_op]; ring
    linarith only [hsq, hid]
  -- Bound |(2 lpp + δ lp) v vp| ≤ (δ / 2) l (vp)² + (72 / δ) l v²:
  have hcross_bd :
      -(2 * lpp + δ * lp t) * v t * vp t ≤
        (δ / 2) * l t * (vp t) ^ 2 + (72 / δ) * l t * (v t) ^ 2 := by
    have hcoeff : |2 * lpp + δ * lp t| ≤ 12 * l t := by
      have h1 : |2 * lpp| ≤ 8 * l t := by
        rw [abs_mul, abs_of_pos two_pos]; linarith only [hlpp_le]
      have h2 : |δ * lp t| ≤ 4 * l t := by
        rw [abs_mul, abs_of_pos hδ_pos, abs_of_nonneg hlp_nn]
        nlinarith only [hδ_pos, hδ_lt2, hlp_nn, hlp_le, hl_pos]
      linarith only [abs_add_le (2 * lpp) (δ * lp t), h1, h2]
    have hprod_abs : -(2 * lpp + δ * lp t) * v t * vp t ≤ 12 * l t * |v t| * |vp t| := by
      have ha : -(2 * lpp + δ * lp t) * v t * vp t ≤ |(2 * lpp + δ * lp t) * v t * vp t| := by
        have : -((2 * lpp + δ * lp t) * v t * vp t) = -(2 * lpp + δ * lp t) * v t * vp t := by ring
        rw [← this]; exact neg_le_abs _
      rw [abs_mul, abs_mul] at ha
      have hb : |2 * lpp + δ * lp t| * |v t| * |vp t| ≤ (12 * l t) * |v t| * |vp t| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)) (abs_nonneg _)
      exact ha.trans hb
    have hyoung : 12 * l t * |v t| * |vp t| ≤
        (δ / 2) * l t * (vp t) ^ 2 + (72 / δ) * l t * (v t) ^ 2 := by
      have hsq : 0 ≤ (δ / 2) * l t * (|vp t| - (12 / δ) * |v t|) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith only [hδ_pos]) hl_pos.le) (sq_nonneg _)
      have hid : (δ / 2) * l t * (vp t) ^ 2 + (72 / δ) * l t * (v t) ^ 2 -
          12 * l t * |v t| * |vp t| =
          (δ / 2) * l t * (|vp t| - (12 / δ) * |v t|) ^ 2 := by
        have hv_sq : |v t| ^ 2 = (v t) ^ 2 := sq_abs _
        have hvp_sq : |vp t| ^ 2 = (vp t) ^ 2 := sq_abs _
        field_simp [hδ_pos.ne']
        nlinarith only [hv_sq, hvp_sq]
      linarith only [hsq, hid]
    exact hprod_abs.trans hyoung
  -- Bound small O(l²) and O(l) v² terms by (c_3 / 2) l³ v²:
  have hsmall_v2 :
      ((δ ^ 2 / 8) * (l t) ^ 2 + δ * l t * lp t + (72 / δ) * l t) * (v t) ^ 2 ≤
        (c_3 / 2) * (l t) ^ 3 * (v t) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg (v t))
    have h1 : (δ ^ 2 / 8) * (l t) ^ 2 + δ * l t * lp t ≤ 5 * (l t) ^ 2 := by
      have ha : δ ^ 2 / 8 ≤ 1 := by nlinarith only [hδ_pos, hδ_lt2]
      have hδlp : δ * lp t ≤ 2 * (2 * l t) :=
        mul_le_mul hδ_lt2.le hlp_le hlp_nn zero_le_two
      have hb : δ * l t * lp t ≤ 4 * (l t) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hδlp hl_pos.le
        have hr1 : l t * (δ * lp t) = δ * l t * lp t := by ring
        have hr2 : l t * (2 * (2 * l t)) = 4 * (l t) ^ 2 := by ring
        rw [hr1, hr2] at hm
        exact hm
      nlinarith only [ha, hb, sq_nonneg (l t)]
    have h2 : 5 * (l t) ^ 2 ≤ (c_3 / 4) * (l t) ^ 3 := by
      have hm : 20 ≤ c_3 * l t := (div_le_iff₀' hc3_pos).mp hl_ge20
      nlinarith only [hm, sq_nonneg (l t)]
    have h3 : (72 / δ) * l t ≤ (c_3 / 4) * (l t) ^ 3 := by
      have hm : 288 / δ ≤ c_3 * l t := by
        have h0 := (div_le_iff₀' (mul_pos hδ_pos hc3_pos)).mp hl_ge288
        rw [div_le_iff₀ hδ_pos]
        linarith only [h0]
      have hm2 : (72 / δ) * l t ≤ (c_3 / 4) * (l t) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hm hl_pos.le
        have hrew : c_3 * l t * l t = c_3 * (l t) ^ 2 := by ring
        have hrew72 : (72 / δ) * l t = (1 / 4 : ℝ) * (288 / δ * l t) := by ring
        rw [hrew] at hmul
        rw [hrew72]
        linarith only [hmul]
      have hm3 : (c_3 / 4) * (l t) ^ 2 ≤ (c_3 / 4) * (l t) ^ 3 := by
        have hpow : (l t) ^ 2 ≤ (l t) ^ 3 := by
          have : (l t) ^ 2 * 1 ≤ (l t) ^ 2 * l t :=
            mul_le_mul_of_nonneg_left hl_ge1 (sq_nonneg _)
          linarith only [this]
        exact mul_le_mul_of_nonneg_left hpow (by linarith only [hc3_pos])
      exact hm2.trans hm3
    linarith only [h1, h2, h3]
  -- Combine all bounds:
  have hS2_nn : 0 ≤ S_op ^ 2 := sq_nonneg _
  have hA2_nn : 0 ≤ A_op ^ 2 := sq_nonneg _
  have h4lp_vp : 0 ≤ 4 * lp t * (vp t) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hlp_nn) (sq_nonneg _)
  linarith only [hcomm_id, hzone_v2, hF_bound, hcross_bd, hsmall_v2, hS2_nn, hA2_nn, h4lp_vp]

/-- Cylinder phase integral `Θ_m(t) = ∫_{T_cut}^t D_m(s) ds` for mode `(m₁, m₂)`. -/
def DegenerateHorizonModelOpData.cylPhase (M : DegenerateHorizonModelOpData)
    (T_cut : ℝ) (m₁ m₂ : ℤ) (t : ℝ) : ℝ :=
  ∫ s in T_cut..t, M.cylDrift m₁ m₂ s

lemma DegenerateHorizonModelOpData.hasDerivAt_cylPhase (M : DegenerateHorizonModelOpData)
    {r₁ T_cut t : ℝ} (m₁ m₂ : ℤ)
    (hT_cut : -Real.log r₁ < T_cut)
    (ht : -Real.log r₁ < t)
    (hcal : ∀ s : ℝ, -Real.log r₁ ≤ s →
      HasDerivAt (M.cylDrift m₁ m₂) (M.cylDriftDeriv m₁ m₂ s) s) :
    HasDerivAt (M.cylPhase T_cut m₁ m₂) (M.cylDrift m₁ m₂ t) t := by
  have hcont_on : ContinuousOn (M.cylDrift m₁ m₂) (Ioi (-Real.log r₁)) :=
    fun s hs => (hcal s (le_of_lt hs)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (M.cylDrift m₁ m₂) volume T_cut t := by
    have hsub : Set.uIcc T_cut t ⊆ Ioi (-Real.log r₁) := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      change -Real.log r₁ < s
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    exact (hcont_on.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (M.cylDrift m₁ m₂) (𝓝 t) volume :=
    ⟨Ioi (-Real.log r₁), isOpen_Ioi.mem_nhds ht, hcont_on.aestronglyMeasurable measurableSet_Ioi⟩
  have hca : ContinuousAt (M.cylDrift m₁ m₂) t := (hcal t ht.le).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hca

lemma DegenerateHorizonModelOpData.cylPhase_self (M : DegenerateHorizonModelOpData)
    (T_cut : ℝ) (m₁ m₂ : ℤ) :
    M.cylPhase T_cut m₁ m₂ T_cut = 0 := by
  unfold DegenerateHorizonModelOpData.cylPhase; simp

/-- Complex phase-and-Carleman conjugated Fourier mode
`w_m(t) = exp(Ψ(t) - i Θ_m(t)) û_m(t)` and its first two `t`-derivatives. -/
def phaseConjFactor (M : DegenerateHorizonModelOpData) (Ψ : ℝ → ℝ) (T_cut : ℝ)
    (m₁ m₂ : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((Ψ t : ℂ) - Complex.I * (M.cylPhase T_cut m₁ m₂ t : ℂ))

def phaseConjW (M : DegenerateHorizonModelOpData) (u : Vec3 → ℝ) (Ψ : ℝ → ℝ) (T_cut : ℝ)
    (m₁ m₂ : ℤ) (t : ℝ) : ℂ :=
  phaseConjFactor M Ψ T_cut m₁ m₂ t * torus2FourierCoeff (cylField u T_cut t) m₁ m₂

def phaseConjWp (M : DegenerateHorizonModelOpData) (u : Vec3 → ℝ) (Ψ l : ℝ → ℝ) (T_cut : ℝ)
    (m₁ m₂ : ℤ) (t : ℝ) : ℂ :=
  phaseConjFactor M Ψ T_cut m₁ m₂ t *
    (torus2FourierCoeff (cylFieldDt u T_cut t) m₁ m₂ +
      ((l t : ℂ) - Complex.I * (M.cylDrift m₁ m₂ t : ℂ)) *
        torus2FourierCoeff (cylField u T_cut t) m₁ m₂)

def phaseConjWpp (M : DegenerateHorizonModelOpData) (u : Vec3 → ℝ) (Ψ l lp : ℝ → ℝ) (T_cut : ℝ)
    (m₁ m₂ : ℤ) (t : ℝ) : ℂ :=
  phaseConjFactor M Ψ T_cut m₁ m₂ t *
    (torus2FourierCoeff (cylFieldDt2 u T_cut t) m₁ m₂ +
      2 * ((l t : ℂ) - Complex.I * (M.cylDrift m₁ m₂ t : ℂ)) *
        torus2FourierCoeff (cylFieldDt u T_cut t) m₁ m₂ +
      (((lp t : ℂ) - Complex.I * (M.cylDriftDeriv m₁ m₂ t : ℂ)) +
        ((l t : ℂ) - Complex.I * (M.cylDrift m₁ m₂ t : ℂ)) ^ 2) *
        torus2FourierCoeff (cylField u T_cut t) m₁ m₂)

lemma norm_phaseConjFactor (M : DegenerateHorizonModelOpData) (Ψ : ℝ → ℝ) (T_cut : ℝ)
    (m₁ m₂ : ℤ) (t : ℝ) :
    ‖phaseConjFactor M Ψ T_cut m₁ m₂ t‖ = Real.exp (Ψ t) := by
  unfold phaseConjFactor
  rw [Complex.norm_exp ((Ψ t : ℂ) - Complex.I * (M.cylPhase T_cut m₁ m₂ t : ℂ))]
  simp

/-- Unified real boundary Carleman flux across all `(m₁, m₂) ∈ ℤ²`:
uses `zeroModeCarlemanFlux` on `(0, 0)` and `modCarlemanFlux` on `.re` and `.im` of `phaseConjW`
for `(m₁, m₂) ≠ (0, 0)`. -/
def unifiedModeCarlemanFlux (M : DegenerateHorizonModelOpData) (u : Vec3 → ℝ)
    (Ψ l lp : ℝ → ℝ) (δ T_cut : ℝ) (m₁ m₂ : ℤ) (t : ℝ) : ℝ :=
  if m₁ = 0 ∧ m₂ = 0 then
    zeroModeCarlemanFlux Ψ l
      (fun s => (torus2FourierCoeff (cylField u T_cut s) 0 0).re)
      (fun s => (torus2FourierCoeff (cylFieldDt u T_cut s) 0 0).re) t +
    zeroModeCarlemanFlux Ψ l
      (fun s => (torus2FourierCoeff (cylField u T_cut s) 0 0).im)
      (fun s => (torus2FourierCoeff (cylFieldDt u T_cut s) 0 0).im) t
  else
    modCarlemanFlux l lp (M.cylDrift m₁ m₂) (M.cylQuad m₁ m₂) δ
      (fun s => (phaseConjW M u Ψ T_cut m₁ m₂ s).re)
      (fun s => (phaseConjWp M u Ψ l T_cut m₁ m₂ s).re) t +
    modCarlemanFlux l lp (M.cylDrift m₁ m₂) (M.cylQuad m₁ m₂) δ
      (fun s => (phaseConjW M u Ψ T_cut m₁ m₂ s).im)
      (fun s => (phaseConjWp M u Ψ l T_cut m₁ m₂ s).im) t

lemma unifiedModeCarlemanFlux_at_T_cut (M : DegenerateHorizonModelOpData) (u : Vec3 → ℝ)
    (Ψ l lp : ℝ → ℝ) (δ T_cut : ℝ) (m₁ m₂ : ℤ) :
    unifiedModeCarlemanFlux M u Ψ l lp δ T_cut m₁ m₂ T_cut = 0 := by
  have hχ_ev : cylCutoff T_cut =ᶠ[𝓝 T_cut] 0 := cylCutoff_eventually_zero (by linarith)
  have hχ0 : cylCutoff T_cut T_cut = 0 := hχ_ev.eq_of_nhds
  have hd10 : deriv (cylCutoff T_cut) T_cut = 0 := by
    simpa [deriv_const'] using hχ_ev.deriv.eq_of_nhds
  have hfield0 : cylField u T_cut T_cut = fun _ _ => 0 := by
    ext x y; unfold cylField; simp [hχ0]
  have hdt0 : cylFieldDt u T_cut T_cut = fun _ _ => 0 := by
    ext x y; unfold cylFieldDt; simp [hχ0, hd10]
  have hfc0 : ∀ m₁' m₂' : ℤ, torus2FourierCoeff (fun _ _ : ℝ => (0 : ℝ)) m₁' m₂' = 0 := by
    intro m₁' m₂'
    have hrow0 : fourierRowY (fun _ _ : ℝ => (0 : ℝ)) m₂' = fun _ => 0 := by
      ext x; rw [fourierRowY_eq_integral]; simp
    unfold torus2FourierCoeff
    rw [hrow0, fourierCoeffOn_eq_integral]; simp
  unfold unifiedModeCarlemanFlux zeroModeCarlemanFlux modCarlemanFlux saturatedCarlemanFlux
    phaseConjW phaseConjWp
  dsimp only
  rw [hfield0, hdt0]
  by_cases h0 : m₁ = 0 ∧ m₂ = 0
  · simp only [h0, and_self, ↓reduceIte, hfc0, Complex.zero_re, Complex.zero_im, mul_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero]
  · simp only [h0, ↓reduceIte, hfc0, mul_zero, add_zero, Complex.zero_re, Complex.zero_im,
      zero_pow (by decide : 2 ≠ 0), sub_zero]

/-- Upper bound on `|unifiedModeCarlemanFlux|` in terms of `‖û_m'(t)‖²` and `‖û_m(t)‖²`, containing
at most quadratic frequency weights `(D_m(t)² + Q_m(t)) ‖û_m(t)‖²`. -/
lemma abs_unifiedModeCarlemanFlux_le (M : DegenerateHorizonModelOpData) (u : Vec3 → ℝ)
    {Ψ l lp : ℝ → ℝ} {δ T_cut : ℝ} (m₁ m₂ : ℤ) {t : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt2 : δ < 2)
    (hl_pos : 0 < l t) (hlp_nn : 0 ≤ lp t) (hlp_le : lp t ≤ 2 * l t)
    (hQ_nn : 0 ≤ M.cylQuad m₁ m₂ t) :
    |unifiedModeCarlemanFlux M u Ψ l lp δ T_cut m₁ m₂ t| ≤
      Real.exp (2 * Ψ t) *
        (10 * l t * ‖torus2FourierCoeff (cylFieldDt u T_cut t) m₁ m₂‖ ^ 2 +
         (12 * (l t) ^ 3 + 2 * (l t) ^ 2 + 3 * l t +
           12 * l t * ((M.cylDrift m₁ m₂ t) ^ 2 + M.cylQuad m₁ m₂ t)) *
           ‖torus2FourierCoeff (cylField u T_cut t) m₁ m₂‖ ^ 2) := by
  have hexp2 : (Real.exp (Ψ t)) ^ 2 = Real.exp (2 * Ψ t) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hnorm_re_im : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  by_cases h0 : m₁ = 0 ∧ m₂ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    unfold unifiedModeCarlemanFlux zeroModeCarlemanFlux
    simp only [and_self, ↓reduceIte]
    set u0 := torus2FourierCoeff (cylField u T_cut t) 0 0
    set up0 := torus2FourierCoeff (cylFieldDt u T_cut t) 0 0
    have hpos_val :
        0 ≤ l t * (Real.exp (Ψ t) * up0.re) ^ 2 + (1 / 2 : ℝ) * (l t) ^ 3 * (Real.exp (Ψ t) * u0.re) ^ 2 +
          (l t * (Real.exp (Ψ t) * up0.im) ^ 2 + (1 / 2 : ℝ) * (l t) ^ 3 * (Real.exp (Ψ t) * u0.im) ^ 2) := by
      positivity
    rw [abs_of_nonneg hpos_val]
    have hrew :
        l t * (Real.exp (Ψ t) * up0.re) ^ 2 + (1 / 2 : ℝ) * (l t) ^ 3 * (Real.exp (Ψ t) * u0.re) ^ 2 +
          (l t * (Real.exp (Ψ t) * up0.im) ^ 2 + (1 / 2 : ℝ) * (l t) ^ 3 * (Real.exp (Ψ t) * u0.im) ^ 2) =
        (Real.exp (Ψ t)) ^ 2 *
          (l t * (up0.re ^ 2 + up0.im ^ 2) + (1 / 2 : ℝ) * (l t) ^ 3 * (u0.re ^ 2 + u0.im ^ 2)) := by
      ring
    rw [hrew, hexp2, hnorm_re_im u0, hnorm_re_im up0]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hDQ0 : 0 ≤ 12 * l t * ((M.cylDrift 0 0 t) ^ 2 + M.cylQuad 0 0 t) :=
      mul_nonneg (mul_nonneg (by norm_num) hl_pos.le) (add_nonneg (sq_nonneg _) hQ_nn)
    nlinarith only [hl_pos, sq_nonneg ‖up0‖, sq_nonneg ‖u0‖, sq_nonneg (l t),
      pow_pos hl_pos 3, hDQ0]
  · unfold unifiedModeCarlemanFlux
    simp only [h0, ↓reduceIte]
    set um := torus2FourierCoeff (cylField u T_cut t) m₁ m₂
    set upm := torus2FourierCoeff (cylFieldDt u T_cut t) m₁ m₂
    set wm := phaseConjW M u Ψ T_cut m₁ m₂ t
    set wpm := phaseConjWp M u Ψ l T_cut m₁ m₂ t
    set D_val := M.cylDrift m₁ m₂ t
    set Q_val := M.cylQuad m₁ m₂ t
    have hwm_norm : wm.re ^ 2 + wm.im ^ 2 = Real.exp (2 * Ψ t) * ‖um‖ ^ 2 := by
      rw [hnorm_re_im wm]
      dsimp [wm, phaseConjW]
      rw [norm_mul, norm_phaseConjFactor, mul_pow, hexp2]
    have hwpm_norm :
        wpm.re ^ 2 + wpm.im ^ 2 ≤
          Real.exp (2 * Ψ t) * (2 * ‖upm‖ ^ 2 + 2 * ((l t) ^ 2 + D_val ^ 2) * ‖um‖ ^ 2) := by
      rw [hnorm_re_im wpm]
      dsimp [wpm, phaseConjWp]
      rw [norm_mul, norm_phaseConjFactor, mul_pow, hexp2]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have htri : ‖upm + ((l t : ℂ) - Complex.I * (D_val : ℂ)) * um‖ ≤
          ‖upm‖ + ‖((l t : ℂ) - Complex.I * (D_val : ℂ)) * um‖ := norm_add_le _ _
      have hsq2 : ‖upm + ((l t : ℂ) - Complex.I * (D_val : ℂ)) * um‖ ^ 2 ≤
          2 * ‖upm‖ ^ 2 + 2 * ‖((l t : ℂ) - Complex.I * (D_val : ℂ)) * um‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : 0 ≤ (‖upm‖ - ‖((l t : ℂ) - Complex.I * (D_val : ℂ)) * um‖) ^ 2 := sq_nonneg _
        linarith only [h1, h2]
      have hld : ‖((l t : ℂ) - Complex.I * (D_val : ℂ)) * um‖ ^ 2 =
          ((l t) ^ 2 + D_val ^ 2) * ‖um‖ ^ 2 := by
        rw [norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq ((l t : ℂ) - Complex.I * (D_val : ℂ))]
        have hre : ((l t : ℂ) - Complex.I * (D_val : ℂ)).re = l t := by simp
        have him : ((l t : ℂ) - Complex.I * (D_val : ℂ)).im = -D_val := by simp
        rw [Complex.normSq_apply, hre, him]; ring
      rw [hld] at hsq2
      dsimp only [upm, um, D_val] at hsq2
      linarith only [hsq2]
    -- Pointwise bound on |modCarlemanFlux| for any single real component (v, vp):
    have hcomp_bd : ∀ v_c vp_c : ℝ,
        |2 * l t * vp_c ^ 2 + (2 * lp t + δ * l t) * v_c * vp_c +
          2 * l t * ((l t) ^ 2 + D_val ^ 2 - Q_val) * v_c ^ 2 - δ * (l t) ^ 2 * v_c ^ 2| ≤
        5 * l t * vp_c ^ 2 +
          (2 * (l t) ^ 3 + 2 * (l t) ^ 2 + 3 * l t + 2 * l t * (D_val ^ 2 + Q_val)) * v_c ^ 2 := by
      intro v_c vp_c
      have hc1 : |2 * l t * vp_c ^ 2| ≤ 2 * l t * vp_c ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hl_pos.le) (sq_nonneg _))]
      have hc2 : |(2 * lp t + δ * l t) * v_c * vp_c| ≤ 3 * l t * v_c ^ 2 + 3 * l t * vp_c ^ 2 := by
        have hδl : δ * l t ≤ 2 * l t := mul_le_mul_of_nonneg_right hδ_lt2.le hl_pos.le
        have h2lp : 2 * lp t + δ * l t ≤ 6 * l t := by linarith only [hlp_le, hδl]
        have h2lp_nn : 0 ≤ 2 * lp t + δ * l t :=
          add_nonneg (mul_nonneg zero_le_two hlp_nn) (mul_nonneg hδ_pos.le hl_pos.le)
        rw [abs_mul, abs_mul, abs_of_nonneg h2lp_nn]
        have hm1 : (2 * lp t + δ * l t) * |v_c| * |vp_c| ≤ (6 * l t) * |v_c| * |vp_c| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2lp (abs_nonneg _)) (abs_nonneg _)
        have hm2 : (6 * l t) * |v_c| * |vp_c| ≤ 3 * l t * v_c ^ 2 + 3 * l t * vp_c ^ 2 := by
          have hsq : 0 ≤ 3 * l t * (|v_c| - |vp_c|) ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) hl_pos.le) (sq_nonneg _)
          have hexp_sq : 3 * l t * (|v_c| - |vp_c|) ^ 2 =
              3 * l t * |v_c| ^ 2 + 3 * l t * |vp_c| ^ 2 - 6 * l t * |v_c| * |vp_c| := by ring
          rw [hexp_sq, sq_abs, sq_abs] at hsq
          linarith only [hsq]
        exact hm1.trans hm2
      have hc3 : |2 * l t * ((l t) ^ 2 + D_val ^ 2 - Q_val) * v_c ^ 2 - δ * (l t) ^ 2 * v_c ^ 2| ≤
          (2 * (l t) ^ 3 + 2 * (l t) ^ 2 + 2 * l t * (D_val ^ 2 + Q_val)) * v_c ^ 2 := by
        have hrew : 2 * l t * ((l t) ^ 2 + D_val ^ 2 - Q_val) * v_c ^ 2 - δ * (l t) ^ 2 * v_c ^ 2 =
            (2 * (l t) ^ 3 - δ * (l t) ^ 2 + 2 * l t * D_val ^ 2 - 2 * l t * Q_val) * v_c ^ 2 := by
          ring
        rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg v_c)]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg v_c)
        rw [abs_le]
        constructor
        · nlinarith only [hl_pos, hδ_pos, hδ_lt2, sq_nonneg (l t), sq_nonneg D_val, hQ_nn]
        · nlinarith only [hl_pos, hδ_pos, hδ_lt2, sq_nonneg (l t), sq_nonneg D_val, hQ_nn]
      have htri1 := abs_sub
        (2 * l t * vp_c ^ 2 + (2 * lp t + δ * l t) * v_c * vp_c +
          2 * l t * ((l t) ^ 2 + D_val ^ 2 - Q_val) * v_c ^ 2)
        (δ * (l t) ^ 2 * v_c ^ 2)
      -- Better: split directly as (term1 + term2) + term3:
      have hsplit :
          2 * l t * vp_c ^ 2 + (2 * lp t + δ * l t) * v_c * vp_c +
            2 * l t * ((l t) ^ 2 + D_val ^ 2 - Q_val) * v_c ^ 2 - δ * (l t) ^ 2 * v_c ^ 2 =
          (2 * l t * vp_c ^ 2 + (2 * lp t + δ * l t) * v_c * vp_c) +
            (2 * l t * ((l t) ^ 2 + D_val ^ 2 - Q_val) * v_c ^ 2 - δ * (l t) ^ 2 * v_c ^ 2) := by
        ring
      rw [hsplit]
      have ht1 := abs_add_le
        (2 * l t * vp_c ^ 2 + (2 * lp t + δ * l t) * v_c * vp_c)
        (2 * l t * ((l t) ^ 2 + D_val ^ 2 - Q_val) * v_c ^ 2 - δ * (l t) ^ 2 * v_c ^ 2)
      have ht2 := abs_add_le (2 * l t * vp_c ^ 2) ((2 * lp t + δ * l t) * v_c * vp_c)
      linarith only [ht1, ht2, hc1, hc2, hc3]
    unfold modCarlemanFlux saturatedCarlemanFlux
    have hre := hcomp_bd wm.re wpm.re
    have him := hcomp_bd wm.im wpm.im
    have htri := abs_add_le
      (2 * l t * wpm.re ^ 2 + (2 * lp t + δ * l t) * wm.re * wpm.re +
        2 * l t * ((l t) ^ 2 + D_val ^ 2 - Q_val) * wm.re ^ 2 - δ * (l t) ^ 2 * wm.re ^ 2)
      (2 * l t * wpm.im ^ 2 + (2 * lp t + δ * l t) * wm.im * wpm.im +
        2 * l t * ((l t) ^ 2 + D_val ^ 2 - Q_val) * wm.im ^ 2 - δ * (l t) ^ 2 * wm.im ^ 2)
    have hsum_re_im :
        5 * l t * wpm.re ^ 2 +
          (2 * (l t) ^ 3 + 2 * (l t) ^ 2 + 3 * l t + 2 * l t * (D_val ^ 2 + Q_val)) * wm.re ^ 2 +
        (5 * l t * wpm.im ^ 2 +
          (2 * (l t) ^ 3 + 2 * (l t) ^ 2 + 3 * l t + 2 * l t * (D_val ^ 2 + Q_val)) * wm.im ^ 2) =
        5 * l t * (wpm.re ^ 2 + wpm.im ^ 2) +
          (2 * (l t) ^ 3 + 2 * (l t) ^ 2 + 3 * l t + 2 * l t * (D_val ^ 2 + Q_val)) *
            (wm.re ^ 2 + wm.im ^ 2) := by
      ring
    have hm_wpm := mul_le_mul_of_nonneg_left hwpm_norm (by linarith only [hl_pos] : 0 ≤ 5 * l t)
    rw [hwm_norm] at hsum_re_im
    have hnonneg_Q : 0 ≤ Real.exp (2 * Ψ t) * (10 * l t * Q_val * ‖um‖ ^ 2) :=
      mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl_pos.le) hQ_nn) (sq_nonneg _))
    linarith only [htri, hre, him, hsum_re_im, hm_wpm, hnonneg_Q]

/-- **Record-Jump Parameter Selection Lemma**:
for any `M` with `M.Ω₁ ≠ 0`, `Irrational (M.Ω₂ / M.Ω₁)`, and any target slope threshold `L_goal > 0`,
there exists a record-jump Carleman parameter `Λ ≥ 1` such that `L_goal ≤ satSlope κ σ Λ T_cut`
and every nonzero mode `(m₁, m₂) ≠ (0, 0)` satisfies
`12 * δ * Λ ^ 2 ≤ c_D' * (M.cylDrift m₁ m₂ t) ^ 2 + c_Q' * M.cylQuad m₁ m₂ t` across the entire
transition and plateau `t ≥ max T_cut (satTime σ Λ)`. -/
lemma exists_saturated_record_jump_scale (M : DegenerateHorizonModelOpData)
    (hΩ₁ : M.Ω₁ ≠ 0) (hIrr : Irrational (M.Ω₂ / M.Ω₁))
    {r₁ δ κ σ c_q C_b c_D' c_Q' T_cut L_goal : ℝ}
    (hδ_pos : 0 < δ) (hκ_pos : 0 < κ) (hκ_half : κ < 1 / 2)
    (hσ_gt2 : 2 < σ) (hκσ_lt1 : κ * σ < 1)
    (hcq_pos : 0 < c_q) (hCb_pos : 0 < C_b) (hcD_pos : 0 < c_D') (hcQ_pos : 0 < c_Q')
    (hT_cut : -Real.log r₁ ≤ T_cut)
    (hcal : ∀ t : ℝ, -Real.log r₁ ≤ t →
      M.a (Real.exp (-t)) ≤ 2 * M.a 0 ∧
      0 < M.a (Real.exp (-t)) ∧
      |M.b₁ (Real.exp (-t))| ≤ C_b ∧
      |M.b₂ (Real.exp (-t))| ≤ C_b ∧
      ∀ m₁ m₂ : ℤ, c_q * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ≤ M.cylQuad m₁ m₂ t) :
    ∃ Λ : ℝ,
      1 ≤ Λ ∧
      T_cut ≤ satTime σ Λ ∧
      L_goal ≤ satSlope κ σ Λ T_cut ∧
      ∀ (m₁ m₂ : ℤ), (m₁ ≠ 0 ∨ m₂ ≠ 0) →
        ∀ t : ℝ, T_cut ≤ t → satTime σ Λ ≤ t →
          12 * δ * Λ ^ 2 ≤ c_D' * (M.cylDrift m₁ m₂ t) ^ 2 + c_Q' * M.cylQuad m₁ m₂ t := by
  let C₀ : ℝ := Real.sqrt (24 * δ / (c_Q' * c_q)) + 1
  have hC0_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hC0_sq : 24 * δ ≤ c_Q' * c_q * C₀ ^ 2 := by
    have h1 : Real.sqrt (24 * δ / (c_Q' * c_q)) ≤ C₀ := by dsimp [C₀]; linarith
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (div_pos (by positivity) (mul_pos hcQ_pos hcq_pos)).le] at h2
    have hm := mul_le_mul_of_nonneg_left h2 (mul_pos hcQ_pos hcq_pos).le
    have hsimp : c_Q' * c_q * (24 * δ / (c_Q' * c_q)) = 24 * δ := by
      field_simp [(mul_pos hcQ_pos hcq_pos).ne']
    rwa [hsimp] at hm
  have hσ_pos : 0 < σ := by linarith
  have h1mκσ : 0 < 1 - κ * σ := by linarith
  have hεσ_pos : 0 < σ - 2 := by linarith
  -- Choose threshold Λ_min ≥ 1 ensuring:
  -- (a) T_cut ≤ σ log Λ  (i.e. exp (T_cut / σ) ≤ Λ)
  -- (b) L_goal ≤ Λ ^ (1 - κ σ) * exp (κ T_cut)  (i.e. (max L_goal 1 * exp (-κ T_cut)) ^ (1 / (1 - κ σ)) ≤ Λ)
  -- (c) (|M.Ω₁| / (3 C₀)) * Λ ^ (σ - 2) ≥ C_b * C₀ + 2 * M.a 0 * √(12 δ / c_D')
  let K_slope : ℝ := max L_goal 1 * Real.exp (-κ * T_cut) + 1
  have hKs_pos : 0 < K_slope := by dsimp [K_slope]; positivity
  let K_drift : ℝ :=
    (3 * C₀ / |M.Ω₁|) * (C_b * C₀ + 2 * M.a 0 * Real.sqrt (12 * δ / c_D')) + 1
  have hKd_pos : 0 < K_drift := by
    dsimp [K_drift]
    have hΩ_pos : 0 < |M.Ω₁| := abs_pos.mpr hΩ₁
    have ha0_pos : 0 < M.a 0 := M.a_pos
    positivity
  let Λ_min : ℝ :=
    max 1 (max (Real.exp (T_cut / σ))
      (max (K_slope ^ (1 / (1 - κ * σ))) (K_drift ^ (1 / (σ - 2)))))
  obtain ⟨B, hB⟩ := exists_nat_gt (C₀ * Λ_min)
  obtain ⟨n, hBn, hjump⟩ := exists_record_jump hIrr B
  let Q : ℕ := n + 1
  let Λ : ℝ := (Q : ℝ) / C₀
  have hQ1 : 1 ≤ Q := Nat.succ_pos n
  have hBQ : (B : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hBn
  have hΛ_gt_min : Λ_min < Λ := by
    dsimp [Λ]
    rw [lt_div_iff₀' hC0_pos]
    exact hB.trans hBQ
  have hΛ_ge1 : 1 ≤ Λ := (le_max_left _ _).trans hΛ_gt_min.le
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ_ge1
  have hT_le_sat : T_cut ≤ satTime σ Λ := by
    have hexp_le : Real.exp (T_cut / σ) ≤ Λ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hΛ_gt_min.le
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, div_le_iff₀' hσ_pos] at hlog
    simpa [satTime] using hlog
  have hslope_ge : L_goal ≤ satSlope κ σ Λ T_cut := by
    have hpow_le : K_slope ^ (1 / (1 - κ * σ)) ≤ Λ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hΛ_gt_min.le
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hKs_pos.le _) hpow_le h1mκσ.le
    rw [← Real.rpow_mul hKs_pos.le, one_div_mul_cancel h1mκσ.ne', Real.rpow_one] at hr
    have hl_eq : satSlope κ σ Λ T_cut = Λ ^ (1 - κ * σ) * Real.exp (κ * T_cut) := by
      unfold satSlope
      change (if T_cut ≤ satTime σ Λ then _ else _) = _
      simp only [hT_le_sat, ↓reduceIte]
    rw [hl_eq]
    have hmul := mul_le_mul_of_nonneg_right hr (Real.exp_pos (κ * T_cut)).le
    have hKs_ge : max L_goal 1 * Real.exp (-κ * T_cut) ≤ K_slope := by
      dsimp [K_slope]; linarith
    have hmul2 := mul_le_mul_of_nonneg_right hKs_ge (Real.exp_pos (κ * T_cut)).le
    have hprod1 : max L_goal 1 * Real.exp (-κ * T_cut) * Real.exp (κ * T_cut) = max L_goal 1 := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hprod1] at hmul2
    exact (le_max_left L_goal 1).trans (hmul2.trans hmul)
  refine ⟨Λ, hΛ_ge1, hT_le_sat, hslope_ge, ?_⟩
  intro m₁ m₂ hne t ht_cut ht_sat
  obtain ⟨ha_hi, ha_pos, hb1_bd, hb2_bd, hQ_lb⟩ := hcal t (hT_cut.trans ht_cut)
  have hQ_nn : 0 ≤ c_Q' * M.cylQuad m₁ m₂ t :=
    mul_nonneg hcQ_pos.le
      (le_trans (mul_nonneg hcq_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))) (hQ_lb m₁ m₂))
  have hD_nn : 0 ≤ c_D' * (M.cylDrift m₁ m₂ t) ^ 2 := mul_nonneg hcD_pos.le (sq_nonneg _)
  have hQ_eq : (Q : ℝ) = C₀ * Λ := by
    dsimp [Λ]; field_simp [hC0_pos.ne']
  have hnatAbs_real : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
    rcases Int.natAbs_eq z with h | h
    · have hz : (z : ℝ) = ((z.natAbs : ℕ) : ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) h
      rw [hz, abs_of_nonneg (Nat.cast_nonneg _)]
    · have hz : (z : ℝ) = -((z.natAbs : ℕ) : ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) h
      rw [hz, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  by_cases hlow : m₁.natAbs + m₂.natAbs ≤ Q
  · -- Low nonzero modes: record jump lower bound on |Ω · m| + e^t ≥ Λ^σ beats O(Λ) twist drift!
    have hm2_le : m₂.natAbs ≤ n + 1 := by omega
    have hlin := abs_int_add_mul_gt_of_record_jump hjump hne hm2_le
    have hω_eq : (m₁ : ℝ) * M.Ω₁ + (m₂ : ℝ) * M.Ω₂ =
        M.Ω₁ * ((m₁ : ℝ) + (M.Ω₂ / M.Ω₁) * (m₂ : ℝ)) := by
      field_simp [hΩ₁]
    have h3Q : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≤ 3 * (Q : ℝ) := by
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      dsimp [Q]; linarith
    have hω_gt : |M.Ω₁| / (3 * (Q : ℝ)) ≤ |M.Ω₁ * (m₁ : ℝ) + M.Ω₂ * (m₂ : ℝ)| := by
      have hcomm : M.Ω₁ * (m₁ : ℝ) + M.Ω₂ * (m₂ : ℝ) = (m₁ : ℝ) * M.Ω₁ + (m₂ : ℝ) * M.Ω₂ := by
        ring
      rw [hcomm, hω_eq, abs_mul]
      have h1 : 1 / (3 * (Q : ℝ)) ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h3Q
      calc
        |M.Ω₁| / (3 * (Q : ℝ)) = |M.Ω₁| * (1 / (3 * (Q : ℝ))) := by ring
        _ ≤ |M.Ω₁| * (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg M.Ω₁)
        _ ≤ |M.Ω₁| * |(m₁ : ℝ) + (M.Ω₂ / M.Ω₁) * (m₂ : ℝ)| :=
          mul_le_mul_of_nonneg_left hlin.le (abs_nonneg M.Ω₁)
    -- e^t ≥ Λ^σ = Λ² * Λ^(σ - 2):
    have hexp_ge : Λ ^ 2 * Λ ^ (σ - 2) ≤ Real.exp t := by
      have h1 : Real.exp (σ * Real.log Λ) ≤ Real.exp t := Real.exp_le_exp.mpr ht_sat
      have h2 : Real.exp (σ * Real.log Λ) = Λ ^ σ := by
        rw [Real.rpow_def_of_pos hΛ_pos]; congr 1; ring
      have h3 : Λ ^ σ = Λ ^ (2 : ℝ) * Λ ^ (σ - 2) := by
        rw [← Real.rpow_add hΛ_pos]; congr 1; ring
      have h4 : Λ ^ (2 : ℝ) = Λ ^ (2 : ℕ) := Real.rpow_two Λ
      rwa [h2, h3, h4] at h1
    have hpow_Kd : K_drift ≤ Λ ^ (σ - 2) := by
      have hp : K_drift ^ (1 / (σ - 2)) ≤ Λ :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hΛ_gt_min.le
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hKd_pos.le _) hp hεσ_pos.le
      rwa [← Real.rpow_mul hKd_pos.le, one_div_mul_cancel hεσ_pos.ne', Real.rpow_one] at hr
    have hΩ_abs_pos : 0 < |M.Ω₁| := abs_pos.mpr hΩ₁
    have hmain_omega :
        (C_b * C₀ + 2 * M.a 0 * Real.sqrt (12 * δ / c_D')) * Λ ≤
          Real.exp t * |M.Ω₁ * (m₁ : ℝ) + M.Ω₂ * (m₂ : ℝ)| := by
      have h1 : (|M.Ω₁| / (3 * C₀)) * K_drift ≥
          C_b * C₀ + 2 * M.a 0 * Real.sqrt (12 * δ / c_D') := by
        dsimp [K_drift]
        have heq : (|M.Ω₁| / (3 * C₀)) *
            ((3 * C₀ / |M.Ω₁|) * (C_b * C₀ + 2 * M.a 0 * Real.sqrt (12 * δ / c_D')) + 1) =
            C_b * C₀ + 2 * M.a 0 * Real.sqrt (12 * δ / c_D') + |M.Ω₁| / (3 * C₀) := by
          field_simp [hC0_pos.ne', hΩ_abs_pos.ne']
        rw [heq]
        have hp : 0 < |M.Ω₁| / (3 * C₀) := div_pos hΩ_abs_pos (by positivity)
        linarith only [hp]
      calc
        (C_b * C₀ + 2 * M.a 0 * Real.sqrt (12 * δ / c_D')) * Λ
            ≤ ((|M.Ω₁| / (3 * C₀)) * K_drift) * Λ :=
              mul_le_mul_of_nonneg_right h1 hΛ_pos.le
        _ ≤ ((|M.Ω₁| / (3 * C₀)) * Λ ^ (σ - 2)) * Λ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_Kd (div_nonneg hΩ_abs_pos.le (by positivity)))
                hΛ_pos.le
        _ = (Λ ^ 2 * Λ ^ (σ - 2)) * (|M.Ω₁| / (3 * (C₀ * Λ))) := by
              field_simp [hC0_pos.ne', hΛ_pos.ne']
        _ = (Λ ^ 2 * Λ ^ (σ - 2)) * (|M.Ω₁| / (3 * (Q : ℝ))) := by rw [← hQ_eq]
        _ ≤ Real.exp t * |M.Ω₁ * (m₁ : ℝ) + M.Ω₂ * (m₂ : ℝ)| :=
              mul_le_mul hexp_ge hω_gt (div_nonneg hΩ_abs_pos.le (by positivity)) (Real.exp_pos t).le
    have hbm_le :
        |M.b₁ (Real.exp (-t)) * (m₁ : ℝ) + M.b₂ (Real.exp (-t)) * (m₂ : ℝ)| ≤ C_b * C₀ * Λ := by
      have hsum_le : |(m₁ : ℝ)| + |(m₂ : ℝ)| ≤ C₀ * Λ := by
        rw [← hQ_eq, ← hnatAbs_real, ← hnatAbs_real, ← Nat.cast_add]
        exact_mod_cast hlow
      have h1 : |M.b₁ (Real.exp (-t)) * (m₁ : ℝ)| ≤ C_b * |(m₁ : ℝ)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb1_bd (abs_nonneg _)
      have h2 : |M.b₂ (Real.exp (-t)) * (m₂ : ℝ)| ≤ C_b * |(m₂ : ℝ)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb2_bd (abs_nonneg _)
      have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
      calc
        |M.b₁ (Real.exp (-t)) * (m₁ : ℝ) + M.b₂ (Real.exp (-t)) * (m₂ : ℝ)|
            ≤ C_b * (|(m₁ : ℝ)| + |(m₂ : ℝ)|) := by linarith only [h3]
        _ ≤ C_b * (C₀ * Λ) := mul_le_mul_of_nonneg_left hsum_le hCb_pos.le
        _ = C_b * C₀ * Λ := by ring
    -- Lower bound |cylDrift m₁ m₂ t|:
    have hnum_ge :
        2 * M.a 0 * Real.sqrt (12 * δ / c_D') * Λ ≤
          |(Real.exp t * M.Ω₁ + M.b₁ (Real.exp (-t))) * (m₁ : ℝ) +
           (Real.exp t * M.Ω₂ + M.b₂ (Real.exp (-t))) * (m₂ : ℝ)| := by
      have hsplit :
          Real.exp t * (M.Ω₁ * (m₁ : ℝ) + M.Ω₂ * (m₂ : ℝ)) =
            ((Real.exp t * M.Ω₁ + M.b₁ (Real.exp (-t))) * (m₁ : ℝ) +
             (Real.exp t * M.Ω₂ + M.b₂ (Real.exp (-t))) * (m₂ : ℝ)) -
            (M.b₁ (Real.exp (-t)) * (m₁ : ℝ) + M.b₂ (Real.exp (-t)) * (m₂ : ℝ)) := by
        ring
      have htri := abs_sub
        ((Real.exp t * M.Ω₁ + M.b₁ (Real.exp (-t))) * (m₁ : ℝ) +
         (Real.exp t * M.Ω₂ + M.b₂ (Real.exp (-t))) * (m₂ : ℝ))
        (M.b₁ (Real.exp (-t)) * (m₁ : ℝ) + M.b₂ (Real.exp (-t)) * (m₂ : ℝ))
      rw [← hsplit, abs_mul, abs_of_pos (Real.exp_pos t)] at htri
      linarith only [htri, hmain_omega, hbm_le]
    have hD_abs_ge : Real.sqrt (12 * δ / c_D') * Λ ≤ |M.cylDrift m₁ m₂ t| := by
      unfold DegenerateHorizonModelOpData.cylDrift
      dsimp only
      rw [abs_div, abs_of_pos ha_pos]
      have h1 : (2 * M.a 0 * Real.sqrt (12 * δ / c_D') * Λ) / (2 * M.a 0) ≤
          |(Real.exp t * M.Ω₁ + M.b₁ (Real.exp (-t))) * (m₁ : ℝ) +
           (Real.exp t * M.Ω₂ + M.b₂ (Real.exp (-t))) * (m₂ : ℝ)| / M.a (Real.exp (-t)) :=
        div_le_div₀ (by positivity) hnum_ge ha_pos ha_hi
      have h2 : (2 * M.a 0 * Real.sqrt (12 * δ / c_D') * Λ) / (2 * M.a 0) =
          Real.sqrt (12 * δ / c_D') * Λ := by
        field_simp [M.a_pos.ne']
      rwa [h2] at h1
    have hD2_ge : 12 * δ * Λ ^ 2 ≤ c_D' * (M.cylDrift m₁ m₂ t) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hD_abs_ge 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (div_pos (by positivity) hcD_pos).le] at hsq
      have hm := mul_le_mul_of_nonneg_left hsq hcD_pos.le
      have hsimp : c_D' * (12 * δ / c_D' * Λ ^ 2) = 12 * δ * Λ ^ 2 := by
        field_simp [hcD_pos.ne']
      rwa [hsimp] at hm
    linarith only [hD2_ge, hQ_nn]
  · -- High modes: |m₁| + |m₂| > Q = C₀ Λ => c_Q' Q_m(t) ≥ 12 δ Λ²!
    have hhigh : Q < m₁.natAbs + m₂.natAbs := not_le.mp hlow
    have hsum_gt : (Q : ℝ) < |(m₁ : ℝ)| + |(m₂ : ℝ)| := by
      rw [← hnatAbs_real, ← hnatAbs_real, ← Nat.cast_add]
      exact_mod_cast hhigh
    have hsq_gt : (Q : ℝ) ^ 2 ≤ 2 * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) := by
      have h1 : (Q : ℝ) ^ 2 ≤ (|(m₁ : ℝ)| + |(m₂ : ℝ)|) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg Q) hsum_gt.le 2
      have h2 : 0 ≤ (|(m₁ : ℝ)| - |(m₂ : ℝ)|) ^ 2 := sq_nonneg _
      nlinarith only [h1, h2, sq_abs (m₁ : ℝ), sq_abs (m₂ : ℝ)]
    have hQ_ge : 12 * δ * Λ ^ 2 ≤ c_Q' * M.cylQuad m₁ m₂ t := by
      have h1 := mul_le_mul_of_nonneg_left (hQ_lb m₁ m₂) hcQ_pos.le
      have h2 : (C₀ ^ 2 / 2) * Λ ^ 2 ≤ (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2 := by
        rw [hQ_eq] at hsq_gt; linarith only [hsq_gt]
      calc
        12 * δ * Λ ^ 2 ≤ (c_Q' * c_q * (C₀ ^ 2 / 2)) * Λ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hC0_sq]) (sq_nonneg Λ)
        _ = c_Q' * (c_q * ((C₀ ^ 2 / 2) * Λ ^ 2)) := by ring
        _ ≤ c_Q' * (c_q * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hcq_pos.le) hcQ_pos.le
        _ ≤ c_Q' * M.cylQuad m₁ m₂ t := h1
    linarith only [hQ_ge, hD_nn]

/-- First and second `t`-derivatives of `torus2FourierCoeff (cylField u T_cut ·) m₁ m₂` on
`t > -log r₁ - 1 / 2`. -/
lemma hasDerivAt_torus2FourierCoeff_cylField_and_Dt
    {u : Vec3 → ℝ} {r₀ r₁ T_cut t : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ r₀ / 2)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (modelSlab3 r₀))
    (ht : -Real.log r₁ - 1 / 2 < t) (m₁ m₂ : ℤ) :
    HasDerivAt (fun s => torus2FourierCoeff (cylField u T_cut s) m₁ m₂)
      (torus2FourierCoeff (cylFieldDt u T_cut t) m₁ m₂) t ∧
    HasDerivAt (fun s => torus2FourierCoeff (cylFieldDt u T_cut s) m₁ m₂)
      (torus2FourierCoeff (cylFieldDt2 u T_cut t) m₁ m₂) t := by
  let a := -Real.log r₁ - 1 / 2
  let b := t + 1
  have ht_mem : t ∈ Ioo a b := ⟨ht, lt_add_one t⟩
  have hOpen := isOpen_modelSlab3 r₀
  have hu0 := contDiffOn_pderiv3 hOpen hu 0
  have hu00 := contDiffOn_pderiv3 hOpen hu0 0
  have hsub : Ioo a b ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ⊆
      Ioi (-Real.log r₁ - 1 / 2) ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    fun p hp => ⟨hp.1.1, trivial, trivial⟩
  have hu_on := (continuousOn_comp_mkVec3_exp hr₁_pos hr₁_half hu).mono hsub
  have hu0_on := (continuousOn_comp_mkVec3_exp hr₁_pos hr₁_half hu0).mono hsub
  have hu00_on := (continuousOn_comp_mkVec3_exp hr₁_pos hr₁_half hu00).mono hsub
  have hχ_sm := contDiff_cylCutoff T_cut
  have hχ0_cont : Continuous fun p : ℝ × ℝ × ℝ => cylCutoff T_cut p.1 :=
    hχ_sm.continuous.comp continuous_fst
  have hχ1_cont : Continuous fun p : ℝ × ℝ × ℝ => deriv (cylCutoff T_cut) p.1 :=
    ((hχ_sm.iterate_deriv 1).continuous).comp continuous_fst
  have hχ2_cont : Continuous fun p : ℝ × ℝ × ℝ => deriv (deriv (cylCutoff T_cut)) p.1 :=
    ((hχ_sm.iterate_deriv 2).continuous).comp continuous_fst
  have hnr_cont : Continuous fun p : ℝ × ℝ × ℝ => -Real.exp (-p.1) := by fun_prop
  have hr_cont : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (-p.1) := by fun_prop
  have hr2_cont : Continuous fun p : ℝ × ℝ × ℝ => (Real.exp (-p.1)) ^ 2 := by fun_prop
  have hF_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylField u T_cut p.1 p.2.1 p.2.2)
      (Ioo a b ×ˢ (Set.univ ×ˢ Set.univ)) :=
    hχ0_cont.continuousOn.mul hu_on
  have hDt_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldDt u T_cut p.1 p.2.1 p.2.2)
      (Ioo a b ×ˢ (Set.univ ×ˢ Set.univ)) :=
    (hχ1_cont.continuousOn.mul hu_on).add (hχ0_cont.continuousOn.mul (hnr_cont.continuousOn.mul hu0_on))
  have hDt2_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldDt2 u T_cut p.1 p.2.1 p.2.2)
      (Ioo a b ×ˢ (Set.univ ×ˢ Set.univ)) :=
    ((hχ2_cont.continuousOn.mul hu_on).add
      ((continuousOn_const.mul hχ1_cont.continuousOn).mul (hnr_cont.continuousOn.mul hu0_on))).add
      (hχ0_cont.continuousOn.mul
        ((hr_cont.continuousOn.mul hu0_on).add (hr2_cont.continuousOn.mul hu00_on)))
  refine ⟨?_, ?_⟩
  · exact hasDerivAt_torus2FourierCoeff_loc ht_mem hF_on hDt_on
      (fun s hs x y =>
        (hasDerivAt_cylField_and_Dt hu (exp_neg_lt_r0_of_gt hr₁_pos hr₁_half hs.1) x y).1)
      m₁ m₂
  · exact hasDerivAt_torus2FourierCoeff_loc ht_mem hDt_on hDt2_on
      (fun s hs x y =>
        (hasDerivAt_cylField_and_Dt hu (exp_neg_lt_r0_of_gt hr₁_pos hr₁_half hs.1) x y).2.1)
      m₁ m₂

/-- `t`-derivatives of `phaseConjW` and `phaseConjWp`, together with the exact phase-conjugated
cylinder principal operator identity `(S_re + A_re) + i (S_im + A_im) = F_m P̂_m - i D_m' w_m`. -/
lemma hasDerivAt_phaseConjW_and_Wp (M : DegenerateHorizonModelOpData)
    {u : Vec3 → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (modelSlab3 M.r₀))
    (hperu : IsPeriodicT2_3 u)
    {Ψ l lp : ℝ → ℝ} {r₁ T_cut t : ℝ} (m₁ m₂ : ℤ)
    (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ M.r₀ / 2)
    (hT_cut : -Real.log r₁ < T_cut) (ht : -Real.log r₁ < t)
    (hΨ : HasDerivAt Ψ (l t) t)
    (hl : HasDerivAt l (lp t) t)
    (hD_all : ∀ s : ℝ, -Real.log r₁ ≤ s →
      HasDerivAt (M.cylDrift m₁ m₂) (M.cylDriftDeriv m₁ m₂ s) s) :
    HasDerivAt (phaseConjW M u Ψ T_cut m₁ m₂) (phaseConjWp M u Ψ l T_cut m₁ m₂ t) t ∧
    HasDerivAt (phaseConjWp M u Ψ l T_cut m₁ m₂) (phaseConjWpp M u Ψ l lp T_cut m₁ m₂ t) t ∧
    phaseConjWpp M u Ψ l lp T_cut m₁ m₂ t +
        (((l t) ^ 2 + (M.cylDrift m₁ m₂ t) ^ 2 - M.cylQuad m₁ m₂ t : ℝ) : ℂ) *
          phaseConjW M u Ψ T_cut m₁ m₂ t -
        2 * (l t : ℂ) * phaseConjWp M u Ψ l T_cut m₁ m₂ t -
        (lp t : ℂ) * phaseConjW M u Ψ T_cut m₁ m₂ t =
      phaseConjFactor M Ψ T_cut m₁ m₂ t *
        torus2FourierCoeff (cylPrincipalOp M u T_cut t) m₁ m₂ -
      Complex.I * (M.cylDriftDeriv m₁ m₂ t : ℂ) * phaseConjW M u Ψ T_cut m₁ m₂ t := by
  have ht_half : -Real.log r₁ - 1 / 2 < t := by linarith
  obtain ⟨hum, hupm⟩ :=
    hasDerivAt_torus2FourierCoeff_cylField_and_Dt (T_cut := T_cut) hr₁_pos hr₁_half hu ht_half m₁ m₂
  have hΘ := M.hasDerivAt_cylPhase m₁ m₂ hT_cut ht hD_all
  have hD := hD_all t ht.le
  have hexp_arg : HasDerivAt
      (fun s => (Ψ s : ℂ) - Complex.I * (M.cylPhase T_cut m₁ m₂ s : ℂ))
      ((l t : ℂ) - Complex.I * (M.cylDrift m₁ m₂ t : ℂ)) t :=
    hΨ.ofReal_comp.sub (hΘ.ofReal_comp.const_mul Complex.I)
  have hF : HasDerivAt (phaseConjFactor M Ψ T_cut m₁ m₂)
      (phaseConjFactor M Ψ T_cut m₁ m₂ t *
        ((l t : ℂ) - Complex.I * (M.cylDrift m₁ m₂ t : ℂ))) t :=
    hexp_arg.cexp
  have hW : HasDerivAt (phaseConjW M u Ψ T_cut m₁ m₂)
      (phaseConjWp M u Ψ l T_cut m₁ m₂ t) t := by
    unfold phaseConjW
    refine (hF.mul hum).congr_deriv ?_
    unfold phaseConjWp
    ring
  have hlam : HasDerivAt
      (fun s => (l s : ℂ) - Complex.I * (M.cylDrift m₁ m₂ s : ℂ))
      ((lp t : ℂ) - Complex.I * (M.cylDriftDeriv m₁ m₂ t : ℂ)) t :=
    hl.ofReal_comp.sub (hD.ofReal_comp.const_mul Complex.I)
  have hWp : HasDerivAt (phaseConjWp M u Ψ l T_cut m₁ m₂)
      (phaseConjWpp M u Ψ l lp T_cut m₁ m₂ t) t := by
    have hinner := hupm.add (hlam.mul hum)
    unfold phaseConjWp
    refine (hF.mul hinner).congr_deriv ?_
    unfold phaseConjWpp
    dsimp only [Pi.add_apply, Pi.mul_apply]
    ring
  refine ⟨hW, hWp, ?_⟩
  have hr_lt : Real.exp (-t) < M.r₀ := exp_neg_lt_r0_of_gt hr₁_pos hr₁_half ht_half
  rw [torus2FourierCoeff_cylPrincipalOp M hu hperu hr_lt m₁ m₂]
  unfold phaseConjWpp phaseConjWp phaseConjW
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- **Unified All-Mode Pointwise Carleman Differential Inequality**:
for every `(m₁, m₂) ∈ ℤ²` (zero mode and nonzero modes alike) and every `t ≥ T_cut > -log r₁`,
`unifiedModeCarlemanFlux` is differentiable at `t` and its derivative dominates the weighted
`(û_m', û_m, |m| û_m)` Carleman bulk energy minus `6 e^{2 Ψ(t)} ‖(P_cyl u_cut)_m^(t)‖²`. -/
lemma unified_mode_carleman_hasDerivAt (M : DegenerateHorizonModelOpData)
    {u : Vec3 → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (modelSlab3 M.r₀))
    (hperu : IsPeriodicT2_3 u)
    {r₁ δ κ σ c_q c_D' c_Q' C_Dp c_3 α₀ Λ T_cut t : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ M.r₀ / 2)
    (hδ_pos : 0 < δ) (hδ_lt2 : δ < 2)
    (hκ_pos : 0 < κ) (hκ_half : κ < 1 / 2)
    (hcq_pos : 0 < c_q) (hcD_pos : 0 < c_D') (hcQ_pos : 0 < c_Q')
    (hc3_pos : 0 < c_3) (hc3_le1 : c_3 ≤ 4 * κ - δ) (hc3_le2 : c_3 ≤ δ / 2)
    (hα0_le_δ : α₀ ≤ δ / 8) (hα0_le_c3 : α₀ ≤ c_3 / 8)
    (hα0_le_cD : α₀ ≤ c_D' / 16) (hα0_le_cQ : α₀ ≤ c_Q' * c_q / 4)
    (hα0_pos : 0 < α₀)
    (hΛ_ge1 : 1 ≤ Λ)
    (hT_cut : -Real.log r₁ < T_cut) (ht_cut : T_cut ≤ t)
    (hl_ge1 : 1 ≤ satSlope κ σ Λ T_cut)
    (hl_ge20 : 20 / c_3 ≤ satSlope κ σ Λ T_cut)
    (hl_ge288 : 288 / (δ * c_3) ≤ satSlope κ σ Λ T_cut)
    (hl_geDp : 24 * C_Dp / min c_D' c_Q' ≤ satSlope κ σ Λ T_cut)
    (hcal_mode : ∀ m₁ m₂ : ℤ, ∀ s : ℝ, -Real.log r₁ ≤ s →
      HasDerivAt (M.cylDrift m₁ m₂) (M.cylDriftDeriv m₁ m₂ s) s ∧
      HasDerivAt (M.cylQuad m₁ m₂) (M.cylQuadDeriv m₁ m₂ s) s ∧
      c_q * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ≤ M.cylQuad m₁ m₂ s ∧
      c_D' * (M.cylDrift m₁ m₂ s) ^ 2 + c_Q' * M.cylQuad m₁ m₂ s ≤
        δ * (M.cylQuad m₁ m₂ s - (M.cylDrift m₁ m₂ s) ^ 2) +
          2 * (2 * M.cylDrift m₁ m₂ s * M.cylDriftDeriv m₁ m₂ s -
            M.cylQuadDeriv m₁ m₂ s) ∧
      (M.cylDriftDeriv m₁ m₂ s) ^ 2 ≤
        C_Dp * ((M.cylDrift m₁ m₂ s) ^ 2 + M.cylQuad m₁ m₂ s))
    (hjump : ∀ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) →
      ∀ s : ℝ, T_cut ≤ s → satTime σ Λ ≤ s →
        12 * δ * Λ ^ 2 ≤ c_D' * (M.cylDrift m₁ m₂ s) ^ 2 + c_Q' * M.cylQuad m₁ m₂ s)
    (m₁ m₂ : ℤ) :
    let Ψ := satWeight κ σ Λ
    let l := satSlope κ σ Λ
    let lp := satSlopeDeriv1 κ σ Λ
    ∃ flux' : ℝ,
      HasDerivAt (unifiedModeCarlemanFlux M u Ψ l lp δ T_cut m₁ m₂) flux' t ∧
      α₀ * Real.exp (2 * Ψ t) *
        (l t * ‖torus2FourierCoeff (cylFieldDt u T_cut t) m₁ m₂‖ ^ 2 +
         (l t) ^ 3 * ‖torus2FourierCoeff (cylField u T_cut t) m₁ m₂‖ ^ 2 +
         l t * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) *
           ‖torus2FourierCoeff (cylField u T_cut t) m₁ m₂‖ ^ 2) ≤
        6 * Real.exp (2 * Ψ t) *
          ‖torus2FourierCoeff (cylPrincipalOp M u T_cut t) m₁ m₂‖ ^ 2 + flux' := by
  intro Ψ l lp
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ_ge1
  have ht_gt : -Real.log r₁ < t := lt_of_lt_of_le hT_cut ht_cut
  have ht_half : -Real.log r₁ - 1 / 2 < t := by linarith
  have hr_lt : Real.exp (-t) < M.r₀ := exp_neg_lt_r0_of_gt hr₁_pos hr₁_half ht_half
  have hΨ_d : HasDerivAt Ψ (l t) t := hasDerivAt_satWeight hκ_pos.ne' hΛ_pos t
  have hl_d : HasDerivAt l (lp t) t := hasDerivAt_satSlope hΛ_pos t
  have hlp_d : HasDerivAt lp (satSlopeDeriv2 κ σ Λ t) t := hasDerivAt_satSlopeDeriv1 hΛ_pos t
  obtain ⟨hl_pos, hl_lt2Λ, hlp_nn, hlp_le, hlpp_le, _⟩ :=
    satSlope_global_bounds (σ := σ) hκ_pos hκ_half hΛ_pos t
  have hl_mono : l T_cut ≤ l t := satSlope_monotone hκ_pos hκ_half hΛ_pos ht_cut
  have hl_t_ge1 : 1 ≤ l t := hl_ge1.trans hl_mono
  have hexp2 : (Real.exp (Ψ t)) ^ 2 = Real.exp (2 * Ψ t) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hnorm_re_im : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  by_cases h0 : m₁ = 0 ∧ m₂ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    obtain ⟨hum, hupm⟩ :=
      hasDerivAt_torus2FourierCoeff_cylField_and_Dt (T_cut := T_cut) hr₁_pos hr₁_half hu ht_half 0 0
    have hy_re : HasDerivAt (fun s => (torus2FourierCoeff (cylField u T_cut s) 0 0).re)
        (torus2FourierCoeff (cylFieldDt u T_cut t) 0 0).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hum
    have hyp_re : HasDerivAt (fun s => (torus2FourierCoeff (cylFieldDt u T_cut s) 0 0).re)
        (torus2FourierCoeff (cylFieldDt2 u T_cut t) 0 0).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hupm
    have hy_im : HasDerivAt (fun s => (torus2FourierCoeff (cylField u T_cut s) 0 0).im)
        (torus2FourierCoeff (cylFieldDt u T_cut t) 0 0).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hum
    have hyp_im : HasDerivAt (fun s => (torus2FourierCoeff (cylFieldDt u T_cut s) 0 0).im)
        (torus2FourierCoeff (cylFieldDt2 u T_cut t) 0 0).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hupm
    obtain ⟨hd_re, hbd_re⟩ := zero_mode_carleman_hasDerivAt hΨ_d hl_d hy_re hyp_re hlp_nn
    obtain ⟨hd_im, hbd_im⟩ := zero_mode_carleman_hasDerivAt hΨ_d hl_d hy_im hyp_im hlp_nn
    have hfun : unifiedModeCarlemanFlux M u Ψ l lp δ T_cut 0 0 =
        fun s =>
          zeroModeCarlemanFlux Ψ l
            (fun τ => (torus2FourierCoeff (cylField u T_cut τ) 0 0).re)
            (fun τ => (torus2FourierCoeff (cylFieldDt u T_cut τ) 0 0).re) s +
          zeroModeCarlemanFlux Ψ l
            (fun τ => (torus2FourierCoeff (cylField u T_cut τ) 0 0).im)
            (fun τ => (torus2FourierCoeff (cylFieldDt u T_cut τ) 0 0).im) s := by
      ext s; unfold unifiedModeCarlemanFlux; simp
    rw [hfun]
    refine ⟨_, hd_re.add hd_im, ?_⟩
    have hP0 : torus2FourierCoeff (cylPrincipalOp M u T_cut t) 0 0 =
        torus2FourierCoeff (cylFieldDt2 u T_cut t) 0 0 := by
      rw [torus2FourierCoeff_cylPrincipalOp M hu hperu hr_lt 0 0]
      have hD0 : M.cylDrift 0 0 t = 0 := by
        unfold DegenerateHorizonModelOpData.cylDrift; simp
      have hQ0 : M.cylQuad 0 0 t = 0 := by
        unfold DegenerateHorizonModelOpData.cylQuad; simp [Fin.sum_univ_two]
      simp [hD0, hQ0]
    rw [hP0]
    set u0 := torus2FourierCoeff (cylField u T_cut t) 0 0
    set up0 := torus2FourierCoeff (cylFieldDt u T_cut t) 0 0
    set upp0 := torus2FourierCoeff (cylFieldDt2 u T_cut t) 0 0
    have hα_half : α₀ ≤ 1 / 2 := by linarith only [hα0_le_δ, hδ_lt2]
    have hl2_ge : α₀ * l t ≤ (1 / 2 : ℝ) * (l t) ^ 2 := by
      have h1 : α₀ * l t ≤ (1 / 2 : ℝ) * l t :=
        mul_le_mul_of_nonneg_right hα_half hl_pos.le
      have h2 : (1 / 2 : ℝ) * l t ≤ (1 / 2 : ℝ) * (l t) ^ 2 := by
        nlinarith only [hl_t_ge1]
      exact h1.trans h2
    have hl4_ge : α₀ * (l t) ^ 3 ≤ (1 / 2 : ℝ) * (l t) ^ 4 := by
      have h1 : α₀ * (l t) ^ 3 ≤ (1 / 2 : ℝ) * (l t) ^ 3 :=
        mul_le_mul_of_nonneg_right hα_half (pow_nonneg hl_pos.le 3)
      have h2 : (l t) ^ 3 * 1 ≤ (l t) ^ 3 * l t :=
        mul_le_mul_of_nonneg_left hl_t_ge1 (pow_nonneg hl_pos.le 3)
      linarith only [h1, h2]
    have hsum_lhs :
        (1 / 2 : ℝ) * (l t) ^ 2 * ((Real.exp (Ψ t) * up0.re) ^ 2 + (Real.exp (Ψ t) * up0.im) ^ 2) +
        (1 / 2 : ℝ) * (l t) ^ 4 * ((Real.exp (Ψ t) * u0.re) ^ 2 + (Real.exp (Ψ t) * u0.im) ^ 2) =
        Real.exp (2 * Ψ t) *
          ((1 / 2 : ℝ) * (l t) ^ 2 * ‖up0‖ ^ 2 + (1 / 2 : ℝ) * (l t) ^ 4 * ‖u0‖ ^ 2) := by
      rw [← hnorm_re_im up0, ← hnorm_re_im u0, ← hexp2]; ring
    have hsum_rhs :
        (Real.exp (Ψ t) * upp0.re) ^ 2 + (Real.exp (Ψ t) * upp0.im) ^ 2 =
          Real.exp (2 * Ψ t) * ‖upp0‖ ^ 2 := by
      rw [← hnorm_re_im upp0, ← hexp2]; ring
    have h1 := mul_le_mul_of_nonneg_right hl2_ge (sq_nonneg ‖up0‖)
    have h2 := mul_le_mul_of_nonneg_right hl4_ge (sq_nonneg ‖u0‖)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.exp_pos (2 * Ψ t)).le
    have h6 : Real.exp (2 * Ψ t) * ‖upp0‖ ^ 2 ≤ 6 * Real.exp (2 * Ψ t) * ‖upp0‖ ^ 2 := by
      have hp : 0 ≤ Real.exp (2 * Ψ t) * ‖upp0‖ ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      linarith only [hp]
    have h00_zero : ((0 : ℤ) : ℝ) ^ 2 + ((0 : ℤ) : ℝ) ^ 2 = 0 := by norm_num
    rw [h00_zero]
    linarith only [hbd_re, hbd_im, hsum_lhs, hsum_rhs, h3, h6]
  · have hne : m₁ ≠ 0 ∨ m₂ ≠ 0 := not_and_or.mp h0
    have hD_all : ∀ s : ℝ, -Real.log r₁ ≤ s →
        HasDerivAt (M.cylDrift m₁ m₂) (M.cylDriftDeriv m₁ m₂ s) s :=
      fun s hs => (hcal_mode m₁ m₂ s hs).1
    obtain ⟨hD_t, hQ_t, hQ_lb, hbulk_t, hDp_t⟩ := hcal_mode m₁ m₂ t ht_gt.le
    obtain ⟨hW_d, hWp_d, hop_id⟩ :=
      hasDerivAt_phaseConjW_and_Wp M hu hperu m₁ m₂ hr₁_pos hr₁_half hT_cut ht_gt
        hΨ_d hl_d hD_all
    have hv_re : HasDerivAt (fun s => (phaseConjW M u Ψ T_cut m₁ m₂ s).re)
        (phaseConjWp M u Ψ l T_cut m₁ m₂ t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hW_d
    have hvp_re : HasDerivAt (fun s => (phaseConjWp M u Ψ l T_cut m₁ m₂ s).re)
        (phaseConjWpp M u Ψ l lp T_cut m₁ m₂ t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hWp_d
    have hv_im : HasDerivAt (fun s => (phaseConjW M u Ψ T_cut m₁ m₂ s).im)
        (phaseConjWp M u Ψ l T_cut m₁ m₂ t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hW_d
    have hvp_im : HasDerivAt (fun s => (phaseConjWp M u Ψ l T_cut m₁ m₂ s).im)
        (phaseConjWpp M u Ψ l lp T_cut m₁ m₂ t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hWp_d
    have hexp_zone : t ≤ satTime σ Λ → lp t = κ * l t := by
      intro htle
      dsimp [lp, l]
      unfold satSlopeDeriv1 satSlope
      dsimp only
      simp only [htle, ↓reduceIte]
    have hplat_zone : satTime σ Λ < t →
        l t ≤ 2 * Λ ∧ 12 * δ * Λ ^ 2 ≤ c_D' * (M.cylDrift m₁ m₂ t) ^ 2 + c_Q' * M.cylQuad m₁ m₂ t :=
      fun htgt => ⟨hl_lt2Λ.le, hjump m₁ m₂ hne t ht_cut htgt.le⟩
    have hQ_nn : 0 ≤ M.cylQuad m₁ m₂ t :=
      le_trans (mul_nonneg hcq_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))) hQ_lb
    have hDQ_nn : 0 ≤ c_D' * (M.cylDrift m₁ m₂ t) ^ 2 + c_Q' * M.cylQuad m₁ m₂ t :=
      add_nonneg (mul_nonneg hcD_pos.le (sq_nonneg _)) (mul_nonneg hcQ_pos.le hQ_nn)
    obtain ⟨f_re', hd_re, hbd_re⟩ :=
      nonzero_mode_real_carleman_hasDerivAt hl_d hlp_d hD_t hQ_t hv_re hvp_re
        hδ_pos hδ_lt2 hc3_pos hc3_le1 hc3_le2 hl_pos hlp_nn hlp_le hlpp_le
        hexp_zone hplat_zone hDQ_nn hbulk_t
        hl_t_ge1 (hl_ge20.trans hl_mono) (hl_ge288.trans hl_mono)
    obtain ⟨f_im', hd_im, hbd_im⟩ :=
      nonzero_mode_real_carleman_hasDerivAt hl_d hlp_d hD_t hQ_t hv_im hvp_im
        hδ_pos hδ_lt2 hc3_pos hc3_le1 hc3_le2 hl_pos hlp_nn hlp_le hlpp_le
        hexp_zone hplat_zone hDQ_nn hbulk_t
        hl_t_ge1 (hl_ge20.trans hl_mono) (hl_ge288.trans hl_mono)
    have hfun : unifiedModeCarlemanFlux M u Ψ l lp δ T_cut m₁ m₂ =
        fun s =>
          modCarlemanFlux l lp (M.cylDrift m₁ m₂) (M.cylQuad m₁ m₂) δ
            (fun τ => (phaseConjW M u Ψ T_cut m₁ m₂ τ).re)
            (fun τ => (phaseConjWp M u Ψ l T_cut m₁ m₂ τ).re) s +
          modCarlemanFlux l lp (M.cylDrift m₁ m₂) (M.cylQuad m₁ m₂) δ
            (fun τ => (phaseConjW M u Ψ T_cut m₁ m₂ τ).im)
            (fun τ => (phaseConjWp M u Ψ l T_cut m₁ m₂ τ).im) s := by
      ext s; unfold unifiedModeCarlemanFlux; simp only [h0, ↓reduceIte]
    rw [hfun]
    refine ⟨f_re' + f_im', hd_re.add hd_im, ?_⟩
    set um := torus2FourierCoeff (cylField u T_cut t) m₁ m₂
    set upm := torus2FourierCoeff (cylFieldDt u T_cut t) m₁ m₂
    set Pm := torus2FourierCoeff (cylPrincipalOp M u T_cut t) m₁ m₂
    set wm := phaseConjW M u Ψ T_cut m₁ m₂ t
    set wpm := phaseConjWp M u Ψ l T_cut m₁ m₂ t
    set wppm := phaseConjWpp M u Ψ l lp T_cut m₁ m₂ t
    set D_val := M.cylDrift m₁ m₂ t
    set Q_val := M.cylQuad m₁ m₂ t
    set Dp_val := M.cylDriftDeriv m₁ m₂ t
    set W_eff : ℝ := (l t) ^ 2 + D_val ^ 2 - Q_val
    -- 1. Bound 3 * ((S_re + A_re)² + (S_im + A_im)²) via hop_id:
    have hSA_sq :
        (wppm.re + W_eff * wm.re + (-2 * l t * wpm.re - lp t * wm.re)) ^ 2 +
        (wppm.im + W_eff * wm.im + (-2 * l t * wpm.im - lp t * wm.im)) ^ 2 ≤
          2 * Real.exp (2 * Ψ t) * ‖Pm‖ ^ 2 + 2 * Dp_val ^ 2 * ‖wm‖ ^ 2 := by
      let Z_lhs : ℂ := wppm + (W_eff : ℂ) * wm - 2 * (l t : ℂ) * wpm - (lp t : ℂ) * wm
      have hre_Z : Z_lhs.re = wppm.re + W_eff * wm.re + (-2 * l t * wpm.re - lp t * wm.re) := by
        dsimp [Z_lhs]; simp; ring
      have him_Z : Z_lhs.im = wppm.im + W_eff * wm.im + (-2 * l t * wpm.im - lp t * wm.im) := by
        dsimp [Z_lhs]; simp; ring
      rw [← hre_Z, ← him_Z, hnorm_re_im Z_lhs]
      have hZ_eq : Z_lhs = phaseConjFactor M Ψ T_cut m₁ m₂ t * Pm -
          Complex.I * (Dp_val : ℂ) * wm := hop_id
      rw [hZ_eq]
      have htri : ‖phaseConjFactor M Ψ T_cut m₁ m₂ t * Pm - Complex.I * (Dp_val : ℂ) * wm‖ ≤
          ‖phaseConjFactor M Ψ T_cut m₁ m₂ t * Pm‖ + ‖Complex.I * (Dp_val : ℂ) * wm‖ :=
        norm_sub_le _ _
      have hsq2 : ‖phaseConjFactor M Ψ T_cut m₁ m₂ t * Pm - Complex.I * (Dp_val : ℂ) * wm‖ ^ 2 ≤
          2 * ‖phaseConjFactor M Ψ T_cut m₁ m₂ t * Pm‖ ^ 2 +
          2 * ‖Complex.I * (Dp_val : ℂ) * wm‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : 0 ≤ (‖phaseConjFactor M Ψ T_cut m₁ m₂ t * Pm‖ -
            ‖Complex.I * (Dp_val : ℂ) * wm‖) ^ 2 := sq_nonneg _
        linarith only [h1, h2]
      have hn1 : ‖phaseConjFactor M Ψ T_cut m₁ m₂ t * Pm‖ ^ 2 = Real.exp (2 * Ψ t) * ‖Pm‖ ^ 2 := by
        rw [norm_mul, norm_phaseConjFactor, mul_pow, hexp2]
      have hn2 : ‖Complex.I * (Dp_val : ℂ) * wm‖ ^ 2 = Dp_val ^ 2 * ‖wm‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      rw [hn1, hn2] at hsq2
      linarith only [hsq2]
    -- 2. Absorb 6 * Dp_val² * ‖wm‖² ≤ (1 / 4) * l t * (c_D' * D_val² + c_Q' * Q_val) * ‖wm‖²:
    have hDp_absorb :
        6 * Dp_val ^ 2 * ‖wm‖ ^ 2 ≤
          (1 / 4 : ℝ) * l t * (c_D' * D_val ^ 2 + c_Q' * Q_val) * ‖wm‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖wm‖)
      let c_min := min c_D' c_Q'
      have hcmin_pos : 0 < c_min := lt_min hcD_pos hcQ_pos
      have hl_Dp_t : 24 * C_Dp / c_min ≤ l t := hl_geDp.trans hl_mono
      have h6CDp : 6 * C_Dp ≤ (1 / 4 : ℝ) * l t * c_min := by
        have hm := (div_le_iff₀' hcmin_pos).mp hl_Dp_t
        linarith only [hm]
      have hcmin_DQ : c_min * (D_val ^ 2 + Q_val) ≤ c_D' * D_val ^ 2 + c_Q' * Q_val := by
        have h1 : c_min * D_val ^ 2 ≤ c_D' * D_val ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        have h2 : c_min * Q_val ≤ c_Q' * Q_val :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hQ_nn
        linarith only [h1, h2]
      calc
        6 * Dp_val ^ 2 ≤ 6 * (C_Dp * (D_val ^ 2 + Q_val)) :=
          mul_le_mul_of_nonneg_left hDp_t (by norm_num)
        _ = (6 * C_Dp) * (D_val ^ 2 + Q_val) := by ring
        _ ≤ ((1 / 4 : ℝ) * l t * c_min) * (D_val ^ 2 + Q_val) :=
          mul_le_mul_of_nonneg_right h6CDp (add_nonneg (sq_nonneg _) hQ_nn)
        _ = (1 / 4 : ℝ) * l t * (c_min * (D_val ^ 2 + Q_val)) := by ring
        _ ≤ (1 / 4 : ℝ) * l t * (c_D' * D_val ^ 2 + c_Q' * Q_val) :=
          mul_le_mul_of_nonneg_left hcmin_DQ (by positivity)
    -- 3. Relate ‖wm‖² and ‖wpm‖² back to e^{2 Ψ t} ‖um‖² and e^{2 Ψ t} ‖upm‖²:
    have hwm_sq : wm.re ^ 2 + wm.im ^ 2 = ‖wm‖ ^ 2 := hnorm_re_im wm
    have hwpm_sq : wpm.re ^ 2 + wpm.im ^ 2 = ‖wpm‖ ^ 2 := hnorm_re_im wpm
    have hwm_um : ‖wm‖ ^ 2 = Real.exp (2 * Ψ t) * ‖um‖ ^ 2 := by
      dsimp [wm, phaseConjW]
      rw [norm_mul, norm_phaseConjFactor, mul_pow, hexp2]
    have hupm_bd :
        Real.exp (2 * Ψ t) * ‖upm‖ ^ 2 ≤
          2 * ‖wpm‖ ^ 2 + 2 * ((l t) ^ 2 + D_val ^ 2) * ‖wm‖ ^ 2 := by
      have hid_up : phaseConjFactor M Ψ T_cut m₁ m₂ t * upm =
          wpm - ((l t : ℂ) - Complex.I * (D_val : ℂ)) * wm := by
        dsimp [wpm, wm, phaseConjWp, phaseConjW]; ring
      have hn_lhs : ‖phaseConjFactor M Ψ T_cut m₁ m₂ t * upm‖ ^ 2 =
          Real.exp (2 * Ψ t) * ‖upm‖ ^ 2 := by
        rw [norm_mul, norm_phaseConjFactor, mul_pow, hexp2]
      rw [← hn_lhs, hid_up]
      have htri : ‖wpm - ((l t : ℂ) - Complex.I * (D_val : ℂ)) * wm‖ ≤
          ‖wpm‖ + ‖((l t : ℂ) - Complex.I * (D_val : ℂ)) * wm‖ := norm_sub_le _ _
      have hsq2 : ‖wpm - ((l t : ℂ) - Complex.I * (D_val : ℂ)) * wm‖ ^ 2 ≤
          2 * ‖wpm‖ ^ 2 + 2 * ‖((l t : ℂ) - Complex.I * (D_val : ℂ)) * wm‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : 0 ≤ (‖wpm‖ - ‖((l t : ℂ) - Complex.I * (D_val : ℂ)) * wm‖) ^ 2 := sq_nonneg _
        linarith only [h1, h2]
      have hld : ‖((l t : ℂ) - Complex.I * (D_val : ℂ)) * wm‖ ^ 2 =
          ((l t) ^ 2 + D_val ^ 2) * ‖wm‖ ^ 2 := by
        rw [norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq ((l t : ℂ) - Complex.I * (D_val : ℂ))]
        have hre : ((l t : ℂ) - Complex.I * (D_val : ℂ)).re = l t := by simp
        have him : ((l t : ℂ) - Complex.I * (D_val : ℂ)).im = -D_val := by simp
        rw [Complex.normSq_apply, hre, him]; ring
      rw [hld] at hsq2
      linarith only [hsq2]
    -- 4. Combine the four α₀ inequalities:
    have h_up_α :
        α₀ * Real.exp (2 * Ψ t) * (l t * ‖upm‖ ^ 2) ≤
          2 * α₀ * l t * ‖wpm‖ ^ 2 + 2 * α₀ * (l t) ^ 3 * ‖wm‖ ^ 2 +
          2 * α₀ * l t * D_val ^ 2 * ‖wm‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hupm_bd (mul_nonneg hα0_pos.le hl_pos.le)
      linarith only [hm]
    have h1_wpm : 2 * α₀ * l t * ‖wpm‖ ^ 2 ≤ (δ / 2) * l t * ‖wpm‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hα0_le_δ, hδ_pos]) hl_pos.le)
        (sq_nonneg _)
    have h2_wm : 3 * α₀ * (l t) ^ 3 * ‖wm‖ ^ 2 ≤ (c_3 / 2) * (l t) ^ 3 * ‖wm‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hα0_le_c3, hc3_pos]) (pow_nonneg hl_pos.le 3))
        (sq_nonneg _)
    have h3_D : 2 * α₀ * l t * D_val ^ 2 * ‖wm‖ ^ 2 ≤ (1 / 4 : ℝ) * l t * (c_D' * D_val ^ 2) * ‖wm‖ ^ 2 := by
      have hc : 2 * α₀ ≤ (1 / 4 : ℝ) * c_D' := by linarith only [hα0_le_cD, hcD_pos]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hl_pos.le) (sq_nonneg D_val))
        (sq_nonneg ‖wm‖)
      linarith only [hm]
    have h4_Q :
        α₀ * l t * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) * ‖wm‖ ^ 2 ≤
          (1 / 4 : ℝ) * l t * (c_Q' * Q_val) * ‖wm‖ ^ 2 := by
      have hm1 : α₀ * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ≤
          (c_Q' * c_q / 4) * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hα0_le_cQ (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hm2 : (c_Q' * c_q / 4) * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ≤ (c_Q' / 4) * Q_val := by
        have h := mul_le_mul_of_nonneg_left hQ_lb (by positivity : 0 ≤ c_Q' / 4)
        linarith only [h]
      have hm3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hm1.trans hm2) hl_pos.le) (sq_nonneg ‖wm‖)
      linarith only [hm3]
    have hsum_re_im :
        (δ / 2) * l t * wpm.re ^ 2 + (c_3 / 2) * (l t) ^ 3 * wm.re ^ 2 +
          (1 / 2 : ℝ) * l t * (c_D' * D_val ^ 2 + c_Q' * Q_val) * wm.re ^ 2 +
        ((δ / 2) * l t * wpm.im ^ 2 + (c_3 / 2) * (l t) ^ 3 * wm.im ^ 2 +
          (1 / 2 : ℝ) * l t * (c_D' * D_val ^ 2 + c_Q' * Q_val) * wm.im ^ 2) =
        (δ / 2) * l t * ‖wpm‖ ^ 2 + (c_3 / 2) * (l t) ^ 3 * ‖wm‖ ^ 2 +
          (1 / 2 : ℝ) * l t * (c_D' * D_val ^ 2 + c_Q' * Q_val) * ‖wm‖ ^ 2 := by
      rw [← hwpm_sq, ← hwm_sq]; ring
    have hgoal_wm :
        α₀ * Real.exp (2 * Ψ t) *
          (l t * ‖upm‖ ^ 2 + (l t) ^ 3 * ‖um‖ ^ 2 +
           l t * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) * ‖um‖ ^ 2) =
        α₀ * Real.exp (2 * Ψ t) * (l t * ‖upm‖ ^ 2) +
          α₀ * (l t) ^ 3 * ‖wm‖ ^ 2 +
          α₀ * l t * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) * ‖wm‖ ^ 2 := by
      rw [hwm_um]; ring
    rw [hgoal_wm]
    have hSA_3 := mul_le_mul_of_nonneg_left hSA_sq (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [hbd_re, hbd_im, hsum_re_im, hSA_3, hDp_absorb,
      h_up_α, h1_wpm, h2_wm, h3_D, h4_Q]

/-! ### 6. Physical-Space Parseval Summation & Proof of `subcritical_model_unique_continuation3` -/

/-- Normalized `L²([0, 2π]²)` energy `(2π)⁻² ∬_{[0, 2π]²} f(x, y)² dx dy` matching `∑' m, ‖f̂_m‖²`. -/
def cylL2Sq (f : ℝ → ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi) ^ 2) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (f x y) ^ 2

lemma cylL2Sq_nonneg (f : ℝ → ℝ → ℝ) : 0 ≤ cylL2Sq f :=
  mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ =>
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => sq_nonneg _)

private lemma intervalIntegrable_of_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := by
  have hu : ContinuousOn f (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  exact hu.intervalIntegrable

lemma cylL2Sq_le_of_abs_le {f : ℝ → ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hbd : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi), |f x y| ≤ C) :
    cylL2Sq f ≤ C ^ 2 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have h_in : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi),
      (∫ y in (0 : ℝ)..(2 * Real.pi), (f x y) ^ 2) ≤ (2 * Real.pi) * C ^ 2 := by
    intro x hx
    by_cases hint : IntervalIntegrable (fun y => (f x y) ^ 2) volume 0 (2 * Real.pi)
    · have hle := intervalIntegral.integral_mono_on h2pi hint intervalIntegrable_const fun y hy => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hbd x hx y hy) 2
        rwa [sq_abs] at h
      simpa using hle
    · rw [intervalIntegral.integral_undef hint]
      positivity
  have h_out :
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (f x y) ^ 2) ≤
        (2 * Real.pi) ^ 2 * C ^ 2 := by
    by_cases hint_x : IntervalIntegrable
        (fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), (f x y) ^ 2) volume 0 (2 * Real.pi)
    · have hle := intervalIntegral.integral_mono_on h2pi hint_x intervalIntegrable_const
        fun x hx => h_in x hx
      have hc : (∫ _x in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi) * C ^ 2) =
          (2 * Real.pi) ^ 2 * C ^ 2 := by simp; ring
      rwa [hc] at hle
    · rw [intervalIntegral.integral_undef hint_x]
      positivity
  unfold cylL2Sq
  have hm := mul_le_mul_of_nonneg_left h_out (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi) ^ 2)
  have hsimp : (1 / (2 * Real.pi) ^ 2) * ((2 * Real.pi) ^ 2 * C ^ 2) = C ^ 2 := by
    field_simp [Real.two_pi_pos.ne']
  rwa [hsimp] at hm

lemma summable_prod_torus2FourierCoeff_sq {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Summable (fun p : ℤ × ℤ => ‖torus2FourierCoeff f p.2 p.1‖ ^ 2) ∧
    (∑' p : ℤ × ℤ, ‖torus2FourierCoeff f p.2 p.1‖ ^ 2) = cylL2Sq f := by
  obtain ⟨h1, h2, h3⟩ := summable_and_tsum_sq_torus2FourierCoeff hf
  have hs : Summable (fun p : ℤ × ℤ => ‖torus2FourierCoeff f p.2 p.1‖ ^ 2) :=
    (summable_prod_of_nonneg fun _ => sq_nonneg _).mpr ⟨h1, h2⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod]
  unfold cylL2Sq
  rw [← h3]
  field_simp [Real.two_pi_pos.ne']

lemma continuousOn_cylL2Sq_of_Ioi {F : ℝ → ℝ → ℝ → ℝ} {T₀ T_cut T_inf : ℝ}
    (hT_cut : T₀ < T_cut)
    (hF : ContinuousOn (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
      (Ioi T₀ ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ)))) :
    ContinuousOn (fun s => cylL2Sq (F s)) (Icc T_cut T_inf) := by
  let G : (ℝ × ℝ) → ℝ → ℝ := fun q y => (F (max T_cut q.1) q.2 y) ^ 2
  have hG_cont : Continuous G.uncurry := by
    have hbase : Continuous fun r : (ℝ × ℝ) × ℝ => F (max T_cut r.1.1) r.1.2 r.2 :=
      hF.comp_continuous
        ((continuous_const.max (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        fun r => ⟨lt_of_lt_of_le hT_cut (le_max_left T_cut r.1.1), trivial, trivial⟩
    exact hbase.pow 2
  let G1 : ℝ → ℝ → ℝ := fun s x => ∫ y in (0 : ℝ)..(2 * Real.pi), G (s, x) y
  have hG1_cont : Continuous G1.uncurry :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hG_cont 0 (2 * Real.pi)
  let G2 : ℝ → ℝ := fun s =>
    (1 / (2 * Real.pi) ^ 2) * ∫ x in (0 : ℝ)..(2 * Real.pi), G1 s x
  have hG2_cont : Continuous G2 :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hG1_cont 0 (2 * Real.pi))
  refine hG2_cont.continuousOn.congr fun s hs => ?_
  have hm : max T_cut s = s := max_eq_right hs.1
  dsimp [G2, G1, G, cylL2Sq]
  simp only [hm]

lemma continuousOn_torus2FourierCoeff_of_Ioi {F : ℝ → ℝ → ℝ → ℝ} {T₀ T_cut T_inf : ℝ}
    (hT_cut : T₀ < T_cut)
    (hF : ContinuousOn (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
      (Ioi T₀ ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ))))
    (m₁ m₂ : ℤ) :
    ContinuousOn (fun s => torus2FourierCoeff (F s) m₁ m₂) (Icc T_cut T_inf) := by
  have hker : ∀ m : ℤ, Continuous fun z : ℝ => fourier (-m) (z : AddCircle (2 * Real.pi)) :=
    fun m => (map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' (2 * Real.pi))
  let G : (ℝ × ℝ) → ℝ → ℂ := fun q y =>
    fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (F (max T_cut q.1) q.2 y : ℂ)
  have hG_cont : Continuous G.uncurry := by
    have hbase : Continuous fun r : (ℝ × ℝ) × ℝ => F (max T_cut r.1.1) r.1.2 r.2 :=
      hF.comp_continuous
        ((continuous_const.max (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        fun r => ⟨lt_of_lt_of_le hT_cut (le_max_left T_cut r.1.1), trivial, trivial⟩
    exact ((hker m₂).comp continuous_snd).mul (Complex.continuous_ofReal.comp hbase)
  let G1 : ℝ → ℝ → ℂ := fun s x =>
    fourier (-m₁) (x : AddCircle (2 * Real.pi)) *
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y in (0 : ℝ)..(2 * Real.pi), G (s, x) y)
  have hG1_cont : Continuous G1.uncurry :=
    ((hker m₁).comp continuous_snd).mul
      (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) hG_cont 0 (2 * Real.pi)))
  let G2 : ℝ → ℂ := fun s =>
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), G1 s x
  have hG2_cont : Continuous G2 :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hG1_cont 0 (2 * Real.pi))
  have hfc_id : ∀ f : ℝ → ℝ → ℝ,
      torus2FourierCoeff f m₁ m₂ =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            fourier (-m₁) (x : AddCircle (2 * Real.pi)) * fourierRowY f m₂ x := fun f => by
    unfold torus2FourierCoeff
    rw [fourierCoeffOn_eq_integral]
    simp [sub_zero, Complex.real_smul, smul_eq_mul]
  refine hG2_cont.continuousOn.congr fun s hs => ?_
  have hm : max T_cut s = s := max_eq_right hs.1
  rw [hfc_id (F s)]
  dsimp [G2]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  dsimp only [G1, G]
  rw [fourierRowY_eq_integral, hm]
  rfl

/-- Joint continuity on `Ioi (-log r₁) × ℝ × ℝ` of `cylField`, `cylFieldDt`, `cylFieldD1`,
`cylFieldD2`, and `cylPrincipalOp`. -/
lemma cylFields_joint_continuousOn_Ioi (M : DegenerateHorizonModelOpData)
    {u : Vec3 → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (modelSlab3 M.r₀))
    {r₁ c_a T_cut : ℝ} (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ M.r₀ / 2) (hca_pos : 0 < c_a)
    (hcal_a : ∀ s : ℝ, -Real.log r₁ ≤ s →
      Real.exp (-s) ∈ Ioo (-M.r₀) M.r₀ ∧ c_a ≤ M.a (Real.exp (-s))) :
    let Ω_dom := Ioi (-Real.log r₁) ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ))
    ContinuousOn (fun p : ℝ × ℝ × ℝ => cylField u T_cut p.1 p.2.1 p.2.2) Ω_dom ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldDt u T_cut p.1 p.2.1 p.2.2) Ω_dom ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldD1 u T_cut p.1 p.2.1 p.2.2) Ω_dom ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldD2 u T_cut p.1 p.2.1 p.2.2) Ω_dom ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ => cylPrincipalOp M u T_cut p.1 p.2.1 p.2.2) Ω_dom := by
  intro Ω_dom
  have hOpen := isOpen_modelSlab3 M.r₀
  have hu0 := contDiffOn_pderiv3 hOpen hu 0
  have hu00 := contDiffOn_pderiv3 hOpen hu0 0
  have hu1 := contDiffOn_pderiv3 hOpen hu 1
  have hu2 := contDiffOn_pderiv3 hOpen hu 2
  have hu10 := contDiffOn_pderiv3 hOpen hu0 1
  have hu20 := contDiffOn_pderiv3 hOpen hu0 2
  have huij : ∀ i j : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 i.succ (pderiv3 j.succ u)) (modelSlab3 M.r₀) :=
    fun i j => contDiffOn_pderiv3 hOpen (contDiffOn_pderiv3 hOpen hu j.succ) i.succ
  have hsub : Ω_dom ⊆ Ioi (-Real.log r₁ - 1 / 2) ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    fun p hp => ⟨by have h : -Real.log r₁ < p.1 := hp.1; show -Real.log r₁ - 1 / 2 < p.1; linarith,
      trivial, trivial⟩
  have hcomp : ∀ {g : Vec3 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) g (modelSlab3 M.r₀) →
      ContinuousOn (fun p : ℝ × ℝ × ℝ => g (mkVec3 (Real.exp (-p.1)) p.2.1 p.2.2)) Ω_dom :=
    fun hg => (continuousOn_comp_mkVec3_exp hr₁_pos hr₁_half hg).mono hsub
  have hχ_sm := contDiff_cylCutoff T_cut
  have hχ0 : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylCutoff T_cut p.1) Ω_dom :=
    (hχ_sm.continuous.comp continuous_fst).continuousOn
  have hχ1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => deriv (cylCutoff T_cut) p.1) Ω_dom :=
    (((hχ_sm.iterate_deriv 1).continuous).comp continuous_fst).continuousOn
  have hχ2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => deriv (deriv (cylCutoff T_cut)) p.1) Ω_dom :=
    (((hχ_sm.iterate_deriv 2).continuous).comp continuous_fst).continuousOn
  have hr_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.exp (-p.1)) Ω_dom :=
    (Real.continuous_exp.comp continuous_fst.neg).continuousOn
  have hnr_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => -Real.exp (-p.1)) Ω_dom := hr_on.neg
  have hexp_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.exp p.1) Ω_dom :=
    (Real.continuous_exp.comp continuous_fst).continuousOn
  have hc_u : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylField u T_cut p.1 p.2.1 p.2.2) Ω_dom :=
    hχ0.mul (hcomp hu)
  have hc_dt : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldDt u T_cut p.1 p.2.1 p.2.2) Ω_dom :=
    (hχ1.mul (hcomp hu)).add (hχ0.mul (hnr_on.mul (hcomp hu0)))
  have hc_dt2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldDt2 u T_cut p.1 p.2.1 p.2.2) Ω_dom :=
    ((hχ2.mul (hcomp hu)).add ((continuousOn_const.mul hχ1).mul (hnr_on.mul (hcomp hu0)))).add
      (hχ0.mul ((hr_on.mul (hcomp hu0)).add ((hr_on.pow 2).mul (hcomp hu00))))
  have hc_d1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldD1 u T_cut p.1 p.2.1 p.2.2) Ω_dom :=
    hχ0.mul (hcomp hu1)
  have hc_d2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldD2 u T_cut p.1 p.2.1 p.2.2) Ω_dom :=
    hχ0.mul (hcomp hu2)
  have hc_dtd1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldDtD1 u T_cut p.1 p.2.1 p.2.2) Ω_dom :=
    (hχ1.mul (hcomp hu1)).add (hχ0.mul (hnr_on.mul (hcomp hu10)))
  have hc_dtd2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldDtD2 u T_cut p.1 p.2.1 p.2.2) Ω_dom :=
    (hχ1.mul (hcomp hu2)).add (hχ0.mul (hnr_on.mul (hcomp hu20)))
  have hc_dij : ∀ i j : Fin 2,
      ContinuousOn (fun p : ℝ × ℝ × ℝ => cylFieldDij u T_cut i j p.1 p.2.1 p.2.2) Ω_dom :=
    fun i j => hχ0.mul (hcomp (huij i j))
  have hr_maps : MapsTo (fun p : ℝ × ℝ × ℝ => Real.exp (-p.1)) Ω_dom (Ioo (-M.r₀) M.r₀) :=
    fun p hp => (hcal_a p.1 (le_of_lt hp.1)).1
  have ha_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => M.a (Real.exp (-p.1))) Ω_dom :=
    M.smooth_a.continuousOn.comp hr_on hr_maps
  have ha_ne : ∀ p ∈ Ω_dom, M.a (Real.exp (-p.1)) ≠ 0 := fun p hp =>
    (lt_of_lt_of_le hca_pos (hcal_a p.1 (le_of_lt hp.1)).2).ne'
  have hb1_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => M.b₁ (Real.exp (-p.1))) Ω_dom :=
    M.smooth_b₁.continuousOn.comp hr_on hr_maps
  have hb2_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => M.b₂ (Real.exp (-p.1))) Ω_dom :=
    M.smooth_b₂.continuousOn.comp hr_on hr_maps
  have hγ_on : ∀ i j : Fin 2,
      ContinuousOn (fun p : ℝ × ℝ × ℝ => M.γInv (Real.exp (-p.1)) i j) Ω_dom :=
    fun i j => (M.smooth_γInv i j).continuousOn.comp hr_on hr_maps
  have hc_pop : ContinuousOn (fun p : ℝ × ℝ × ℝ => cylPrincipalOp M u T_cut p.1 p.2.1 p.2.2) Ω_dom := by
    unfold cylPrincipalOp
    refine ((hc_dt2.sub
      ((continuousOn_const.mul (((hexp_on.mul continuousOn_const).add hb1_on).div ha_on ha_ne)).mul
        hc_dtd1)).sub
      ((continuousOn_const.mul (((hexp_on.mul continuousOn_const).add hb2_on).div ha_on ha_ne)).mul
        hc_dtd2)).add ?_
    exact continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => ((hγ_on i j).div ha_on ha_ne).mul (hc_dij i j)
  exact ⟨hc_u, hc_dt, hc_d1, hc_d2, hc_pop⟩

/-- 2D Parseval identity for the angular gradient `(|m₁|² + |m₂|²) ‖û_m(t)‖²` on `[0, 2π]²`. -/
lemma torus2_parseval_cylField_grad
    {u : Vec3 → ℝ} {r₀ T_cut t : ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (modelSlab3 r₀))
    (hperu : IsPeriodicT2_3 u)
    (hr : Real.exp (-t) < r₀) :
    Summable (fun p : ℤ × ℤ =>
      ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
        ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2) ∧
    (∑' p : ℤ × ℤ,
      ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
        ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2) =
      cylL2Sq (cylFieldD1 u T_cut t) + cylL2Sq (cylFieldD2 u T_cut t) := by
  set r := Real.exp (-t)
  have hOpen := isOpen_modelSlab3 r₀
  have hu1 := contDiffOn_pderiv3 hOpen hu 1
  have hu2 := contDiffOn_pderiv3 hOpen hu 2
  have hmk_cont : Continuous fun p : ℝ × ℝ => mkVec3 r p.1 p.2 := by
    have hsum : (fun p : ℝ × ℝ => mkVec3 r p.1 p.2) =
        fun p : ℝ × ℝ => r • basisVec3 0 + p.1 • basisVec3 1 + p.2 • basisVec3 2 := by
      ext p b; fin_cases b <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
    rw [hsum]; fun_prop
  have hc_u : Continuous (Function.uncurry (cylField u T_cut t)) :=
    continuous_const.mul (hu.continuousOn.comp_continuous hmk_cont fun _ => hr)
  have hc_d1 : Continuous (Function.uncurry (cylFieldD1 u T_cut t)) :=
    continuous_const.mul (hu1.continuousOn.comp_continuous hmk_cont fun _ => hr)
  have hc_d2 : Continuous (Function.uncurry (cylFieldD2 u T_cut t)) :=
    continuous_const.mul (hu2.continuousOn.comp_continuous hmk_cont fun _ => hr)
  have hper1 : ∀ y : ℝ, cylField u T_cut t (2 * Real.pi) y = cylField u T_cut t 0 y := by
    intro y; unfold cylField; have h := (hperu r 0 y).1; rw [zero_add] at h; simp [r, h]
  have hper2 : ∀ x : ℝ, cylField u T_cut t x (2 * Real.pi) = cylField u T_cut t x 0 := by
    intro x; unfold cylField; have h := (hperu r x 0).2; rw [zero_add] at h; simp [r, h]
  have hd1_eq : ∀ p : ℤ × ℤ,
      ‖torus2FourierCoeff (cylFieldD1 u T_cut t) p.2 p.1‖ ^ 2 =
        (p.2 : ℝ) ^ 2 * ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2 := by
    intro p
    rw [torus2FourierCoeff_deriv1 hc_u hc_d1
      (fun x y => (hasDerivAt_cylField_and_Dt hu hr x y).2.2.1) hper1 p.2 p.1]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow]
    have hcast : ‖(p.2 : ℂ)‖ ^ 2 = (p.2 : ℝ) ^ 2 := by
      have h : ‖(p.2 : ℂ)‖ = |(p.2 : ℝ)| := by simp
      rw [h, sq_abs]
    rw [hcast]
  have hd2_eq : ∀ p : ℤ × ℤ,
      ‖torus2FourierCoeff (cylFieldD2 u T_cut t) p.2 p.1‖ ^ 2 =
        (p.1 : ℝ) ^ 2 * ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2 := by
    intro p
    rw [torus2FourierCoeff_deriv2 hc_d2
      (fun x y => (hasDerivAt_cylField_and_Dt hu hr x y).2.2.2.1) hper2 p.2 p.1]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow]
    have hcast : ‖(p.1 : ℂ)‖ ^ 2 = (p.1 : ℝ) ^ 2 := by
      have h : ‖(p.1 : ℂ)‖ = |(p.1 : ℝ)| := by simp
      rw [h, sq_abs]
    rw [hcast]
  obtain ⟨hs1, hts1⟩ := summable_prod_torus2FourierCoeff_sq hc_d1
  obtain ⟨hs2, hts2⟩ := summable_prod_torus2FourierCoeff_sq hc_d2
  have hfun :
      (fun p : ℤ × ℤ =>
        ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
          ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2) =
      fun p : ℤ × ℤ =>
        ‖torus2FourierCoeff (cylFieldD1 u T_cut t) p.2 p.1‖ ^ 2 +
        ‖torus2FourierCoeff (cylFieldD2 u T_cut t) p.2 p.1‖ ^ 2 := by
    ext p; rw [hd1_eq p, hd2_eq p]; ring
  rw [hfun]
  exact ⟨hs1.add hs2, by rw [hs1.tsum_add hs2, hts1, hts2]⟩

/-- Elementary positivity-and-continuity zero lemma on `[a, b]`: if `f ≥ 0` is continuous on `[a, b]`
(`a < b`) with `∫ x in a..b, f x = 0`, then `f x = 0` for all `x ∈ [a, b]`. -/
lemma eq_zero_on_Icc_of_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hnn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hint0 : ∫ x in a..b, f x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hfx_pos : 0 < f x₀ := lt_of_le_of_ne (hnn x₀ hx₀) (Ne.symm hne)
  rw [Metric.continuousOn_iff] at hcont
  obtain ⟨δ, hδ_pos, hball⟩ := hcont x₀ hx₀ (f x₀ / 2) (half_pos hfx_pos)
  let c := max a (x₀ - δ / 2)
  let d := min b (x₀ + δ / 2)
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hcd : c < d := by
    dsimp [c, d]
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    refine ⟨⟨hab, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hx₀.1, hx₀.2, hδ_pos]
  have hsub_cd : Icc c d ⊆ Icc a b := fun x hx => ⟨hac.trans hx.1, hx.2.trans hdb⟩
  have hlow_cd : ∀ x ∈ Icc c d, f x₀ / 2 ≤ f x := by
    intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x₀ - δ / 2 ≤ x := (le_max_right _ _).trans hx.1
      have h2 : x ≤ x₀ + δ / 2 := hx.2.trans (min_le_right _ _)
      constructor <;> linarith
    have hlt := hball x (hsub_cd hx) hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hcont_orig : ContinuousOn f (Icc a b) := by
    rwa [Metric.continuousOn_iff]
  have hint_ac : IntervalIntegrable f volume a c :=
    intervalIntegrable_of_Icc hac (hcont_orig.mono (fun x hx => ⟨hx.1, hx.2.trans (hcd.le.trans hdb)⟩))
  have hint_cd : IntervalIntegrable f volume c d :=
    intervalIntegrable_of_Icc hcd.le (hcont_orig.mono hsub_cd)
  have hint_db : IntervalIntegrable f volume d b :=
    intervalIntegrable_of_Icc hdb (hcont_orig.mono (fun x hx => ⟨(hac.trans hcd.le).trans hx.1, hx.2⟩))
  have hint_ad : IntervalIntegrable f volume a d := hint_ac.trans hint_cd
  have hsplit : (∫ x in a..b, f x) =
      (∫ x in a..c, f x) + (∫ x in c..d, f x) + (∫ x in d..b, f x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_ad hint_db,
        ← intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cd]
  have h1_nn : 0 ≤ ∫ x in a..c, f x :=
    intervalIntegral.integral_nonneg hac fun x hx =>
      hnn x ⟨hx.1, hx.2.trans (hcd.le.trans hdb)⟩
  have h3_nn : 0 ≤ ∫ x in d..b, f x :=
    intervalIntegral.integral_nonneg hdb fun x hx =>
      hnn x ⟨(hac.trans hcd.le).trans hx.1, hx.2⟩
  have h2_ge : (d - c) * (f x₀ / 2) ≤ ∫ x in c..d, f x := by
    have hle := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hint_cd hlow_cd
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith only [hle]
  have h2_pos : 0 < (d - c) * (f x₀ / 2) := mul_pos (sub_pos.mpr hcd) (half_pos hfx_pos)
  linarith

lemma periodicT2_3_shift_int {u : Vec3 → ℝ} (hper : IsPeriodicT2_3 u) :
    ∀ (k₁ k₂ : ℤ) (r φ₁ φ₂ : ℝ),
      u (mkVec3 r (φ₁ + (k₁ : ℝ) * (2 * Real.pi)) (φ₂ + (k₂ : ℝ) * (2 * Real.pi))) =
        u (mkVec3 r φ₁ φ₂) := by
  have h1_nat : ∀ (n : ℕ) (r φ₁ φ₂ : ℝ),
      u (mkVec3 r (φ₁ + (n : ℝ) * (2 * Real.pi)) φ₂) = u (mkVec3 r φ₁ φ₂) := by
    intro n
    induction n with
    | zero => intro r φ₁ φ₂; simp
    | succ m ih =>
      intro r φ₁ φ₂
      have hrw : φ₁ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (φ₁ + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [hrw, (hper r _ φ₂).1, ih]
  have h2_nat : ∀ (n : ℕ) (r φ₁ φ₂ : ℝ),
      u (mkVec3 r φ₁ (φ₂ + (n : ℝ) * (2 * Real.pi))) = u (mkVec3 r φ₁ φ₂) := by
    intro n
    induction n with
    | zero => intro r φ₁ φ₂; simp
    | succ m ih =>
      intro r φ₁ φ₂
      have hrw : φ₂ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (φ₂ + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [hrw, (hper r φ₁ _).2, ih]
  have h1 : ∀ (k₁ : ℤ) (r φ₁ φ₂ : ℝ),
      u (mkVec3 r (φ₁ + (k₁ : ℝ) * (2 * Real.pi)) φ₂) = u (mkVec3 r φ₁ φ₂) := by
    intro k₁ r φ₁ φ₂
    rcases Int.eq_nat_or_neg k₁ with ⟨n, rfl | rfl⟩
    · simpa using h1_nat n r φ₁ φ₂
    · have key := h1_nat n r (φ₁ - (n : ℝ) * (2 * Real.pi)) φ₂
      have hrw : (φ₁ - (n : ℝ) * (2 * Real.pi)) + (n : ℝ) * (2 * Real.pi) = φ₁ := by ring
      rw [hrw] at key
      have hcast : φ₁ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) = φ₁ - (n : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [hcast]
      exact key.symm
  have h2 : ∀ (k₂ : ℤ) (r φ₁ φ₂ : ℝ),
      u (mkVec3 r φ₁ (φ₂ + (k₂ : ℝ) * (2 * Real.pi))) = u (mkVec3 r φ₁ φ₂) := by
    intro k₂ r φ₁ φ₂
    rcases Int.eq_nat_or_neg k₂ with ⟨n, rfl | rfl⟩
    · simpa using h2_nat n r φ₁ φ₂
    · have key := h2_nat n r φ₁ (φ₂ - (n : ℝ) * (2 * Real.pi))
      have hrw : (φ₂ - (n : ℝ) * (2 * Real.pi)) + (n : ℝ) * (2 * Real.pi) = φ₂ := by ring
      rw [hrw] at key
      have hcast : φ₂ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) = φ₂ - (n : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [hcast]
      exact key.symm
  intro k₁ k₂ r φ₁ φ₂
  rw [h1 k₁ r φ₁ _, h2 k₂ r φ₁ φ₂]

/-- Reusable nonnegative countable-sum / `intervalIntegral` interchange on `[a, b]` (`a ≤ b`). -/
private lemma hasSum_intervalIntegral_nonneg_of_Icc {F : ℤ × ℤ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hF_cont : ∀ p : ℤ × ℤ, ContinuousOn (F p) (Icc a b))
    (hF_nn : ∀ p : ℤ × ℤ, ∀ t ∈ Icc a b, 0 ≤ F p t)
    (hF_sum : ∀ t ∈ Icc a b, Summable (fun p : ℤ × ℤ => F p t) ∧ (∑' p : ℤ × ℤ, F p t) = f t)
    (hf_cont : ContinuousOn f (Icc a b)) :
    Summable (fun p : ℤ × ℤ => ∫ t in a..b, F p t) ∧
    (∑' p : ℤ × ℤ, ∫ t in a..b, F p t) = ∫ t in a..b, f t := by
  have huIoc_sub : Ι a b ⊆ Icc a b := by
    intro t ht
    have h := Set.uIoc_subset_uIcc ht
    rwa [Set.uIcc_of_le hab] at h
  have htsum_cont : ContinuousOn (fun t => ∑' p : ℤ × ℤ, F p t) (Icc a b) :=
    hf_cont.congr fun t ht => (hF_sum t ht).2
  have hhs : HasSum (fun p : ℤ × ℤ => ∫ t in a..b, F p t) (∫ t in a..b, f t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (bound := F)
      (fun p => ((hF_cont p).mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc)
      (fun p => Filter.Eventually.of_forall fun t ht => by
        rw [Real.norm_of_nonneg (hF_nn p t (huIoc_sub ht))])
      (Filter.Eventually.of_forall fun t ht => (hF_sum t (huIoc_sub ht)).1)
      (intervalIntegrable_of_Icc hab htsum_cont)
      (Filter.Eventually.of_forall fun t ht => by
        rw [← (hF_sum t (huIoc_sub ht)).2]
        exact (hF_sum t (huIoc_sub ht)).1.hasSum)
  exact ⟨hhs.summable, hhs.tsum_eq⟩

/-- **Integrated Physical-Space `[T_cut, T_inf]` Saturated Carleman Inequality**:
integrates `unified_mode_carleman_hasDerivAt` over `[T_cut, T_inf]` and sums across all `(m₁, m₂) ∈ ℤ²`
via `hasSum_intervalIntegral_nonneg_of_Icc` and 2D Parseval on `[0, 2π]²`. -/
lemma integrated_physical_carleman_estimate (M : DegenerateHorizonModelOpData)
    {u : Vec3 → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (modelSlab3 M.r₀))
    (hperu : IsPeriodicT2_3 u)
    {r₁ δ κ σ c_a c_q C_Q C_b c_D' c_Q' C_Dp c_3 α₀ Λ T_cut T_inf : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ M.r₀ / 2)
    (hδ_pos : 0 < δ) (hδ_lt2 : δ < 2)
    (hκ_pos : 0 < κ) (hκ_half : κ < 1 / 2)
    (hca_pos : 0 < c_a) (hcq_pos : 0 < c_q) (_hCQ_pos : 0 < C_Q) (_hCb_pos : 0 < C_b)
    (hcD_pos : 0 < c_D') (hcQ_pos : 0 < c_Q')
    (hc3_pos : 0 < c_3) (hc3_le1 : c_3 ≤ 4 * κ - δ) (hc3_le2 : c_3 ≤ δ / 2)
    (hα0_le_δ : α₀ ≤ δ / 8) (hα0_le_c3 : α₀ ≤ c_3 / 8)
    (hα0_le_cD : α₀ ≤ c_D' / 16) (hα0_le_cQ : α₀ ≤ c_Q' * c_q / 4)
    (hα0_pos : 0 < α₀)
    (hΛ_ge1 : 1 ≤ Λ)
    (hT_cut : -Real.log r₁ < T_cut) (hT_le : T_cut ≤ T_inf)
    (hl_ge1 : 1 ≤ satSlope κ σ Λ T_cut)
    (hl_ge20 : 20 / c_3 ≤ satSlope κ σ Λ T_cut)
    (hl_ge288 : 288 / (δ * c_3) ≤ satSlope κ σ Λ T_cut)
    (hl_geDp : 24 * C_Dp / min c_D' c_Q' ≤ satSlope κ σ Λ T_cut)
    (hcal : ∀ s : ℝ, -Real.log r₁ ≤ s →
      let r := Real.exp (-s)
      r ∈ Ioo (-M.r₀) M.r₀ ∧
      c_a ≤ M.a r ∧ M.a r ≤ 2 * M.a 0 ∧
      |M.b₁ r| ≤ C_b ∧ |M.b₂ r| ≤ C_b ∧
      ∀ m₁ m₂ : ℤ,
        HasDerivAt (M.cylDrift m₁ m₂) (M.cylDriftDeriv m₁ m₂ s) s ∧
        HasDerivAt (M.cylQuad m₁ m₂) (M.cylQuadDeriv m₁ m₂ s) s ∧
        c_q * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ≤ M.cylQuad m₁ m₂ s ∧
        M.cylQuad m₁ m₂ s ≤ C_Q * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ∧
        c_D' * (M.cylDrift m₁ m₂ s) ^ 2 + c_Q' * M.cylQuad m₁ m₂ s ≤
          δ * (M.cylQuad m₁ m₂ s - (M.cylDrift m₁ m₂ s) ^ 2) +
            2 * (2 * M.cylDrift m₁ m₂ s * M.cylDriftDeriv m₁ m₂ s -
              M.cylQuadDeriv m₁ m₂ s) ∧
        (M.cylDriftDeriv m₁ m₂ s) ^ 2 ≤
          C_Dp * ((M.cylDrift m₁ m₂ s) ^ 2 + M.cylQuad m₁ m₂ s))
    (hjump : ∀ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) →
      ∀ s : ℝ, T_cut ≤ s → satTime σ Λ ≤ s →
        12 * δ * Λ ^ 2 ≤ c_D' * (M.cylDrift m₁ m₂ s) ^ 2 + c_Q' * M.cylQuad m₁ m₂ s) :
    let Ψ := satWeight κ σ Λ
    let l := satSlope κ σ Λ
    let C_flux := (2 / c_a ^ 2) *
      ((Real.exp T_inf * |M.Ω₁| + C_b) ^ 2 + (Real.exp T_inf * |M.Ω₂| + C_b) ^ 2) + C_Q
    (∫ t in T_cut..T_inf,
      α₀ * Real.exp (2 * Ψ t) *
        (l t * cylL2Sq (cylFieldDt u T_cut t) +
         (l t) ^ 3 * cylL2Sq (cylField u T_cut t) +
         l t * (cylL2Sq (cylFieldD1 u T_cut t) + cylL2Sq (cylFieldD2 u T_cut t)))) ≤
    (∫ t in T_cut..T_inf,
      6 * Real.exp (2 * Ψ t) * cylL2Sq (cylPrincipalOp M u T_cut t)) +
    Real.exp (2 * Ψ T_inf) *
      (10 * l T_inf * cylL2Sq (cylFieldDt u T_cut T_inf) +
       (12 * (l T_inf) ^ 3 + 2 * (l T_inf) ^ 2 + 3 * l T_inf) * cylL2Sq (cylField u T_cut T_inf) +
       12 * l T_inf * C_flux *
         (cylL2Sq (cylFieldD1 u T_cut T_inf) + cylL2Sq (cylFieldD2 u T_cut T_inf))) := by
  intro Ψ l C_flux
  let lp := satSlopeDeriv1 κ σ Λ
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ_ge1
  have hΨ_cont : Continuous Ψ :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_satWeight hκ_pos.ne' hΛ_pos s).continuousAt
  have hl_cont : Continuous l :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_satSlope hΛ_pos s).continuousAt
  have hexpΨ_cont : Continuous fun s => Real.exp (2 * Ψ s) :=
    Real.continuous_exp.comp (continuous_const.mul hΨ_cont)
  obtain ⟨hc_u, hc_dt, hc_d1, hc_d2, hc_pop⟩ :=
    cylFields_joint_continuousOn_Ioi M hu (T_cut := T_cut) hr₁_pos hr₁_half hca_pos
      fun s hs => ⟨(hcal s hs).1, (hcal s hs).2.1⟩
  let F_lhs : ℤ × ℤ → ℝ → ℝ := fun p t =>
    α₀ * Real.exp (2 * Ψ t) *
      (l t * ‖torus2FourierCoeff (cylFieldDt u T_cut t) p.2 p.1‖ ^ 2 +
       (l t) ^ 3 * ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2 +
       l t * ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
         ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2)
  let F_rhs : ℤ × ℤ → ℝ → ℝ := fun p t =>
    6 * Real.exp (2 * Ψ t) * ‖torus2FourierCoeff (cylPrincipalOp M u T_cut t) p.2 p.1‖ ^ 2
  let f_lhs : ℝ → ℝ := fun t =>
    α₀ * Real.exp (2 * Ψ t) *
      (l t * cylL2Sq (cylFieldDt u T_cut t) +
       (l t) ^ 3 * cylL2Sq (cylField u T_cut t) +
       l t * (cylL2Sq (cylFieldD1 u T_cut t) + cylL2Sq (cylFieldD2 u T_cut t)))
  let f_rhs : ℝ → ℝ := fun t =>
    6 * Real.exp (2 * Ψ t) * cylL2Sq (cylPrincipalOp M u T_cut t)
  have hFlhs_cont : ∀ p : ℤ × ℤ, ContinuousOn (F_lhs p) (Icc T_cut T_inf) := fun p => by
    have hc1 := ((continuousOn_torus2FourierCoeff_of_Ioi (T_inf := T_inf) hT_cut hc_dt p.2 p.1).norm).pow 2
    have hc2 := ((continuousOn_torus2FourierCoeff_of_Ioi (T_inf := T_inf) hT_cut hc_u p.2 p.1).norm).pow 2
    exact (continuousOn_const.mul hexpΨ_cont.continuousOn).mul
      (((hl_cont.continuousOn.mul hc1).add ((hl_cont.pow 3).continuousOn.mul hc2)).add
        ((hl_cont.continuousOn.mul continuousOn_const).mul hc2))
  have hFrhs_cont : ∀ p : ℤ × ℤ, ContinuousOn (F_rhs p) (Icc T_cut T_inf) := fun p =>
    (continuousOn_const.mul hexpΨ_cont.continuousOn).mul
      (((continuousOn_torus2FourierCoeff_of_Ioi (T_inf := T_inf) hT_cut hc_pop p.2 p.1).norm).pow 2)
  have hflhs_cont : ContinuousOn f_lhs (Icc T_cut T_inf) := by
    have h1 := continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_dt
    have h2 := continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_u
    have h3 := continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_d1
    have h4 := continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_d2
    exact (continuousOn_const.mul hexpΨ_cont.continuousOn).mul
      (((hl_cont.continuousOn.mul h1).add ((hl_cont.pow 3).continuousOn.mul h2)).add
        (hl_cont.continuousOn.mul (h3.add h4)))
  have hfrhs_cont : ContinuousOn f_rhs (Icc T_cut T_inf) :=
    (continuousOn_const.mul hexpΨ_cont.continuousOn).mul
      (continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_pop)
  have hFlhs_nn : ∀ p : ℤ × ℤ, ∀ t ∈ Icc T_cut T_inf, 0 ≤ F_lhs p t := fun p t _ => by
    have hl_p : 0 < l t := (satSlope_global_bounds (σ := σ) hκ_pos hκ_half hΛ_pos t).1
    dsimp [F_lhs]; positivity
  have hFrhs_nn : ∀ p : ℤ × ℤ, ∀ t ∈ Icc T_cut T_inf, 0 ≤ F_rhs p t := fun p t _ => by
    dsimp [F_rhs]; positivity
  have hparseval_at : ∀ t : ℝ, T_cut ≤ t →
      (Summable (fun p : ℤ × ℤ => ‖torus2FourierCoeff (cylFieldDt u T_cut t) p.2 p.1‖ ^ 2) ∧
       (∑' p : ℤ × ℤ, ‖torus2FourierCoeff (cylFieldDt u T_cut t) p.2 p.1‖ ^ 2) =
         cylL2Sq (cylFieldDt u T_cut t)) ∧
      (Summable (fun p : ℤ × ℤ => ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2) ∧
       (∑' p : ℤ × ℤ, ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2) =
         cylL2Sq (cylField u T_cut t)) ∧
      (Summable (fun p : ℤ × ℤ =>
         ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
           ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2) ∧
       (∑' p : ℤ × ℤ,
         ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
           ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2) =
         cylL2Sq (cylFieldD1 u T_cut t) + cylL2Sq (cylFieldD2 u T_cut t)) ∧
      (Summable (fun p : ℤ × ℤ => ‖torus2FourierCoeff (cylPrincipalOp M u T_cut t) p.2 p.1‖ ^ 2) ∧
       (∑' p : ℤ × ℤ, ‖torus2FourierCoeff (cylPrincipalOp M u T_cut t) p.2 p.1‖ ^ 2) =
         cylL2Sq (cylPrincipalOp M u T_cut t)) := by
    intro t ht_ge
    have ht_gt : -Real.log r₁ < t := lt_of_lt_of_le hT_cut ht_ge
    have hr_lt : Real.exp (-t) < M.r₀ :=
      exp_neg_lt_r0_of_gt hr₁_pos hr₁_half (by linarith)
    have hslice : ∀ {G : ℝ → ℝ → ℝ → ℝ},
        ContinuousOn (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
          (Ioi (-Real.log r₁) ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ))) →
        Continuous (Function.uncurry (G t)) := fun hG =>
      hG.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht_gt, trivial, trivial⟩
    exact ⟨summable_prod_torus2FourierCoeff_sq (hslice hc_dt),
           summable_prod_torus2FourierCoeff_sq (hslice hc_u),
           torus2_parseval_cylField_grad hu hperu hr_lt,
           summable_prod_torus2FourierCoeff_sq (hslice hc_pop)⟩
  have hFlhs_sum : ∀ t ∈ Icc T_cut T_inf,
      Summable (fun p : ℤ × ℤ => F_lhs p t) ∧ (∑' p : ℤ × ℤ, F_lhs p t) = f_lhs t := by
    intro t ht
    obtain ⟨⟨hs_dt, hts_dt⟩, ⟨hs_u, hts_u⟩, ⟨hs_gr, hts_gr⟩, _⟩ := hparseval_at t ht.1
    have hs1 := hs_dt.mul_left (l t)
    have hs2 := hs_u.mul_left ((l t) ^ 3)
    have hs3 := hs_gr.mul_left (l t)
    have hs_inner := (hs1.add hs2).add hs3
    have hs_all := hs_inner.mul_left (α₀ * Real.exp (2 * Ψ t))
    have hfun : (fun p : ℤ × ℤ => F_lhs p t) = fun p =>
        (α₀ * Real.exp (2 * Ψ t)) *
          (l t * ‖torus2FourierCoeff (cylFieldDt u T_cut t) p.2 p.1‖ ^ 2 +
           (l t) ^ 3 * ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2 +
           l t * (((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
             ‖torus2FourierCoeff (cylField u T_cut t) p.2 p.1‖ ^ 2)) := by
      ext p; dsimp [F_lhs]; ring
    rw [hfun]
    refine ⟨hs_all, ?_⟩
    rw [tsum_mul_left, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2,
        tsum_mul_left, tsum_mul_left, tsum_mul_left, hts_dt, hts_u, hts_gr]
  have hFrhs_sum : ∀ t ∈ Icc T_cut T_inf,
      Summable (fun p : ℤ × ℤ => F_rhs p t) ∧ (∑' p : ℤ × ℤ, F_rhs p t) = f_rhs t := by
    intro t ht
    obtain ⟨_, _, _, ⟨hs_p, hts_p⟩⟩ := hparseval_at t ht.1
    refine ⟨hs_p.mul_left (6 * Real.exp (2 * Ψ t)), ?_⟩
    dsimp [F_rhs, f_rhs]
    rw [tsum_mul_left, hts_p]
  have hcal_mode : ∀ m₁ m₂ : ℤ, ∀ s : ℝ, -Real.log r₁ ≤ s →
      HasDerivAt (M.cylDrift m₁ m₂) (M.cylDriftDeriv m₁ m₂ s) s ∧
      HasDerivAt (M.cylQuad m₁ m₂) (M.cylQuadDeriv m₁ m₂ s) s ∧
      c_q * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ≤ M.cylQuad m₁ m₂ s ∧
      c_D' * (M.cylDrift m₁ m₂ s) ^ 2 + c_Q' * M.cylQuad m₁ m₂ s ≤
        δ * (M.cylQuad m₁ m₂ s - (M.cylDrift m₁ m₂ s) ^ 2) +
          2 * (2 * M.cylDrift m₁ m₂ s * M.cylDriftDeriv m₁ m₂ s -
            M.cylQuadDeriv m₁ m₂ s) ∧
      (M.cylDriftDeriv m₁ m₂ s) ^ 2 ≤
        C_Dp * ((M.cylDrift m₁ m₂ s) ^ 2 + M.cylQuad m₁ m₂ s) := by
    intro m₁ m₂ s hs
    obtain ⟨hd, hq, hqlb, _, hco, hdp⟩ := (hcal s hs).2.2.2.2.2 m₁ m₂
    exact ⟨hd, hq, hqlb, hco, hdp⟩
  have hmode_int : ∀ p : ℤ × ℤ,
      (∫ t in T_cut..T_inf, F_lhs p t) ≤
        (∫ t in T_cut..T_inf, F_rhs p t) +
          |unifiedModeCarlemanFlux M u Ψ l lp δ T_cut p.2 p.1 T_inf| := by
    intro p
    let g_p : ℝ → ℝ := unifiedModeCarlemanFlux M u Ψ l lp δ T_cut p.2 p.1
    have hmode_s : ∀ s ∈ Icc T_cut T_inf,
        HasDerivAt g_p (deriv g_p s) s ∧ F_lhs p s - F_rhs p s ≤ deriv g_p s := by
      intro s hs
      obtain ⟨flux', hd, hbd⟩ :=
        unified_mode_carleman_hasDerivAt M hu hperu
          hr₁_pos hr₁_half hδ_pos hδ_lt2 hκ_pos hκ_half
          hcq_pos hcD_pos hcQ_pos hc3_pos hc3_le1 hc3_le2
          hα0_le_δ hα0_le_c3 hα0_le_cD hα0_le_cQ hα0_pos
          hΛ_ge1 hT_cut hs.1 hl_ge1 hl_ge20 hl_ge288 hl_geDp
          hcal_mode hjump p.2 p.1
      have hdeq : deriv g_p s = flux' := hd.deriv
      refine ⟨by rwa [hdeq], ?_⟩
      rw [hdeq]
      dsimp [F_lhs, F_rhs]
      linarith only [hbd]
    have hg_cont : ContinuousOn g_p (Icc T_cut T_inf) :=
      fun s hs => (hmode_s s hs).1.continuousAt.continuousWithinAt
    have hsub_int : IntegrableOn (fun s => F_lhs p s - F_rhs p s) (Icc T_cut T_inf) volume :=
      ((hFlhs_cont p).sub (hFrhs_cont p)).integrableOn_Icc
    have hftc := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hT_le hg_cont
      (fun s hs => (hmode_s s ⟨hs.1.le, hs.2.le⟩).1.hasDerivWithinAt)
      hsub_int
      (fun s hs => (hmode_s s ⟨hs.1.le, hs.2.le⟩).2)
    have hint_l : IntervalIntegrable (F_lhs p) volume T_cut T_inf :=
      intervalIntegrable_of_Icc hT_le (hFlhs_cont p)
    have hint_r : IntervalIntegrable (F_rhs p) volume T_cut T_inf :=
      intervalIntegrable_of_Icc hT_le (hFrhs_cont p)
    rw [intervalIntegral.integral_sub hint_l hint_r] at hftc
    have hg0 : g_p T_cut = 0 := unifiedModeCarlemanFlux_at_T_cut M u Ψ l lp δ T_cut p.2 p.1
    rw [hg0, sub_zero] at hftc
    have hle_abs : g_p T_inf ≤ |g_p T_inf| := le_abs_self _
    linarith only [hftc, hle_abs]
  let B_p : ℤ × ℤ → ℝ := fun p =>
    Real.exp (2 * Ψ T_inf) *
      (10 * l T_inf * ‖torus2FourierCoeff (cylFieldDt u T_cut T_inf) p.2 p.1‖ ^ 2 +
       (12 * (l T_inf) ^ 3 + 2 * (l T_inf) ^ 2 + 3 * l T_inf) *
         ‖torus2FourierCoeff (cylField u T_cut T_inf) p.2 p.1‖ ^ 2 +
       12 * l T_inf * C_flux *
         (((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
           ‖torus2FourierCoeff (cylField u T_cut T_inf) p.2 p.1‖ ^ 2))
  have hflux_le_Bp : ∀ p : ℤ × ℤ,
      |unifiedModeCarlemanFlux M u Ψ l lp δ T_cut p.2 p.1 T_inf| ≤ B_p p := by
    intro p
    have hT_gt : -Real.log r₁ < T_inf := lt_of_lt_of_le hT_cut hT_le
    obtain ⟨hl_pos, _, hlp_nn, hlp_le, _, _⟩ :=
      satSlope_global_bounds (σ := σ) hκ_pos hκ_half hΛ_pos T_inf
    obtain ⟨_, hca_le, _, hb1_le, hb2_le, hcm⟩ := hcal T_inf hT_gt.le
    obtain ⟨_, _, hQ_lb, hQ_ub, _, _⟩ := hcm p.2 p.1
    have hQ_nn : 0 ≤ M.cylQuad p.2 p.1 T_inf :=
      le_trans (mul_nonneg hcq_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))) hQ_lb
    have habs_le := abs_unifiedModeCarlemanFlux_le (Ψ := Ψ) (l := l) (lp := lp)
      (δ := δ) (T_cut := T_cut) M u p.2 p.1
      hδ_pos hδ_lt2 hl_pos hlp_nn hlp_le hQ_nn
    have hDQ_le : (M.cylDrift p.2 p.1 T_inf) ^ 2 + M.cylQuad p.2 p.1 T_inf ≤
        C_flux * ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) := by
      set r_inf := Real.exp (-T_inf)
      let A₁ := Real.exp T_inf * |M.Ω₁| + C_b
      let A₂ := Real.exp T_inf * |M.Ω₂| + C_b
      have hA1_bd : |Real.exp T_inf * M.Ω₁ + M.b₁ r_inf| ≤ A₁ := by
        have h1 : |Real.exp T_inf * M.Ω₁| = Real.exp T_inf * |M.Ω₁| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        linarith [abs_add_le (Real.exp T_inf * M.Ω₁) (M.b₁ r_inf), h1, hb1_le]
      have hA2_bd : |Real.exp T_inf * M.Ω₂ + M.b₂ r_inf| ≤ A₂ := by
        have h1 : |Real.exp T_inf * M.Ω₂| = Real.exp T_inf * |M.Ω₂| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        linarith [abs_add_le (Real.exp T_inf * M.Ω₂) (M.b₂ r_inf), h1, hb2_le]
      have hnum_bd :
          |((Real.exp T_inf * M.Ω₁ + M.b₁ r_inf) * (p.2 : ℝ) +
            (Real.exp T_inf * M.Ω₂ + M.b₂ r_inf) * (p.1 : ℝ))| ≤
            A₁ * |(p.2 : ℝ)| + A₂ * |(p.1 : ℝ)| := by
        have h1 : |(Real.exp T_inf * M.Ω₁ + M.b₁ r_inf) * (p.2 : ℝ)| ≤ A₁ * |(p.2 : ℝ)| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hA1_bd (abs_nonneg _)
        have h2 : |(Real.exp T_inf * M.Ω₂ + M.b₂ r_inf) * (p.1 : ℝ)| ≤ A₂ * |(p.1 : ℝ)| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hA2_bd (abs_nonneg _)
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hnum_sq :
          ((Real.exp T_inf * M.Ω₁ + M.b₁ r_inf) * (p.2 : ℝ) +
           (Real.exp T_inf * M.Ω₂ + M.b₂ r_inf) * (p.1 : ℝ)) ^ 2 ≤
            2 * (A₁ ^ 2 + A₂ ^ 2) * ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hnum_bd 2
        rw [sq_abs] at h1
        have hcs : 0 ≤ (A₁ * |(p.1 : ℝ)| - A₂ * |(p.2 : ℝ)|) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ A₁ ^ 2 * |(p.1 : ℝ)| ^ 2 + A₂ ^ 2 * |(p.2 : ℝ)| ^ 2 := by positivity
        nlinarith only [h1, hcs, h2, sq_abs (p.2 : ℝ), sq_abs (p.1 : ℝ)]
      have hD_sq : (M.cylDrift p.2 p.1 T_inf) ^ 2 ≤
          (2 / c_a ^ 2) * (A₁ ^ 2 + A₂ ^ 2) * ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) := by
        unfold DegenerateHorizonModelOpData.cylDrift
        dsimp only
        rw [div_pow]
        have hca_sq : c_a ^ 2 ≤ (M.a r_inf) ^ 2 := pow_le_pow_left₀ hca_pos.le hca_le 2
        have hdiv := div_le_div₀ (by positivity) hnum_sq (sq_pos_of_pos hca_pos) hca_sq
        have hrw : 2 * (A₁ ^ 2 + A₂ ^ 2) * ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) / c_a ^ 2 =
            (2 / c_a ^ 2) * (A₁ ^ 2 + A₂ ^ 2) * ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) := by ring
        rwa [hrw] at hdiv
      dsimp [C_flux]
      linarith only [hD_sq, hQ_ub]
    refine habs_le.trans ?_
    dsimp [B_p]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDQ_le (by positivity : 0 ≤ 12 * l T_inf))
      (sq_nonneg ‖torus2FourierCoeff (cylField u T_cut T_inf) p.2 p.1‖)
    linarith only [hm]
  obtain ⟨⟨hs_dt_inf, hts_dt_inf⟩, ⟨hs_u_inf, hts_u_inf⟩, ⟨hs_gr_inf, hts_gr_inf⟩, _⟩ :=
    hparseval_at T_inf hT_le
  have hBp_sum :
      Summable B_p ∧
      (∑' p : ℤ × ℤ, B_p p) =
        Real.exp (2 * Ψ T_inf) *
          (10 * l T_inf * cylL2Sq (cylFieldDt u T_cut T_inf) +
           (12 * (l T_inf) ^ 3 + 2 * (l T_inf) ^ 2 + 3 * l T_inf) *
             cylL2Sq (cylField u T_cut T_inf) +
           12 * l T_inf * C_flux *
             (cylL2Sq (cylFieldD1 u T_cut T_inf) + cylL2Sq (cylFieldD2 u T_cut T_inf))) := by
    have hs1 := hs_dt_inf.mul_left (10 * l T_inf)
    have hs2 := hs_u_inf.mul_left (12 * (l T_inf) ^ 3 + 2 * (l T_inf) ^ 2 + 3 * l T_inf)
    have hs3 := hs_gr_inf.mul_left (12 * l T_inf * C_flux)
    have hs_in := (hs1.add hs2).add hs3
    refine ⟨hs_in.mul_left (Real.exp (2 * Ψ T_inf)), ?_⟩
    dsimp [B_p]
    rw [tsum_mul_left, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2,
        tsum_mul_left, tsum_mul_left, tsum_mul_left,
        hts_dt_inf, hts_u_inf, hts_gr_inf]
  obtain ⟨hs_int_l, hts_int_l⟩ :=
    hasSum_intervalIntegral_nonneg_of_Icc hT_le hFlhs_cont hFlhs_nn hFlhs_sum hflhs_cont
  obtain ⟨hs_int_r, hts_int_r⟩ :=
    hasSum_intervalIntegral_nonneg_of_Icc hT_le hFrhs_cont hFrhs_nn hFrhs_sum hfrhs_cont
  have hts_le := hs_int_l.tsum_le_tsum
    (fun p => by have h1 := hmode_int p; have h2 := hflux_le_Bp p; linarith only [h1, h2])
    (hs_int_r.add hBp_sum.1)
  rw [hts_int_l, hs_int_r.tsum_add hBp_sum.1, hts_int_r, hBp_sum.2] at hts_le
  exact hts_le

/-- Factored lower-order `L²([0, 2π]²)` bound on `cylPrincipalOp M u T_cut t` for `t ≥ T_cut + 1`. -/
private lemma lower_order_cylPrincipalOp_l2_bound (M : DegenerateHorizonModelOpData)
    {V₀ V₁ V₂ W u : Vec3 → ℝ}
    (hV₀ : ContDiffOn ℝ (⊤ : ℕ∞) V₀ (modelSlab3 M.r₀))
    (hV₁ : ContDiffOn ℝ (⊤ : ℕ∞) V₁ (modelSlab3 M.r₀))
    (hV₂ : ContDiffOn ℝ (⊤ : ℕ∞) V₂ (modelSlab3 M.r₀))
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) W (modelSlab3 M.r₀))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (modelSlab3 M.r₀))
    (hpde : ∀ z ∈ modelPosSlab3 M.r₀,
      M.applyP0 u z +
        V₀ z * (z 0) * pderiv3 0 u z +
        V₁ z * pderiv3 1 u z +
        V₂ z * pderiv3 2 u z +
        W z * u z = 0)
    {r₁ c_a T_cut : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ M.r₀ / 2) (hca_pos : 0 < c_a)
    (hT_cut : -Real.log r₁ < T_cut)
    (hcal_a : ∀ s : ℝ, -Real.log r₁ ≤ s →
      Real.exp (-s) ∈ Ioo (-M.r₀) M.r₀ ∧ c_a ≤ M.a (Real.exp (-s))) :
    ∃ M_low : ℝ,
      1 ≤ M_low ∧
      ∀ t : ℝ, T_cut + 1 ≤ t →
        6 * cylL2Sq (cylPrincipalOp M u T_cut t) ≤
          24 * M_low ^ 2 *
            (cylL2Sq (cylFieldDt u T_cut t) +
             cylL2Sq (cylField u T_cut t) +
             (cylL2Sq (cylFieldD1 u T_cut t) + cylL2Sq (cylFieldD2 u T_cut t))) := by
  have hr₁_lt_r₀ : r₁ < M.r₀ := by linarith [M.hr₀]
  let K_box : Set (ℝ × ℝ × ℝ) :=
    Icc 0 r₁ ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi))
  have hK_comp : IsCompact K_box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmk_3 : Continuous fun q : ℝ × ℝ × ℝ => mkVec3 q.1 q.2.1 q.2.2 := by
    have hsum : (fun q : ℝ × ℝ × ℝ => mkVec3 q.1 q.2.1 q.2.2) =
        fun q : ℝ × ℝ × ℝ => q.1 • basisVec3 0 + q.2.1 • basisVec3 1 + q.2.2 • basisVec3 2 := by
      ext q b; fin_cases b <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
    rw [hsum]; fun_prop
  have hK_maps_r : MapsTo (fun q : ℝ × ℝ × ℝ => q.1) K_box (Ioo (-M.r₀) M.r₀) :=
    fun q hq => ⟨by linarith [hq.1.1, M.hr₀], lt_of_le_of_lt hq.1.2 hr₁_lt_r₀⟩
  have hK_maps_z : MapsTo (fun q : ℝ × ℝ × ℝ => mkVec3 q.1 q.2.1 q.2.2) K_box (modelSlab3 M.r₀) :=
    fun q hq => by change q.1 < M.r₀; exact lt_of_le_of_lt hq.1.2 hr₁_lt_r₀
  have hlow_sum_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ =>
        |M.a q.1 - M.c₀ q.1 - V₀ (mkVec3 q.1 q.2.1 q.2.2)| +
        |V₁ (mkVec3 q.1 q.2.1 q.2.2)| +
        |V₂ (mkVec3 q.1 q.2.1 q.2.2)| +
        |W (mkVec3 q.1 q.2.1 q.2.2)|) K_box := by
    have hca : ContinuousOn (fun q : ℝ × ℝ × ℝ => M.a q.1) K_box :=
      M.smooth_a.continuousOn.comp continuousOn_fst hK_maps_r
    have hcc : ContinuousOn (fun q : ℝ × ℝ × ℝ => M.c₀ q.1) K_box :=
      M.smooth_c₀.continuousOn.comp continuousOn_fst hK_maps_r
    have h0 : ContinuousOn (fun q : ℝ × ℝ × ℝ => V₀ (mkVec3 q.1 q.2.1 q.2.2)) K_box :=
      hV₀.continuousOn.comp hmk_3.continuousOn hK_maps_z
    have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ => V₁ (mkVec3 q.1 q.2.1 q.2.2)) K_box :=
      hV₁.continuousOn.comp hmk_3.continuousOn hK_maps_z
    have h2 : ContinuousOn (fun q : ℝ × ℝ × ℝ => V₂ (mkVec3 q.1 q.2.1 q.2.2)) K_box :=
      hV₂.continuousOn.comp hmk_3.continuousOn hK_maps_z
    have hw : ContinuousOn (fun q : ℝ × ℝ × ℝ => W (mkVec3 q.1 q.2.1 q.2.2)) K_box :=
      hW.continuousOn.comp hmk_3.continuousOn hK_maps_z
    exact ((((hca.sub hcc).sub h0).abs.add h1.abs).add h2.abs).add hw.abs
  obtain ⟨B_num, hB_num⟩ := hK_comp.exists_bound_of_continuousOn hlow_sum_cont
  let M_low : ℝ := max 1 (|B_num| / c_a)
  refine ⟨M_low, le_max_left _ _, ?_⟩
  obtain ⟨hc_u, hc_dt, hc_d1, hc_d2, hc_pop⟩ :=
    cylFields_joint_continuousOn_Ioi M hu (T_cut := T_cut) hr₁_pos hr₁_half hca_pos hcal_a
  intro t ht1
  have ht_gt : -Real.log r₁ < t := by linarith
  obtain ⟨hr_Ioo, hca_le⟩ := hcal_a t ht_gt.le
  have ha_pos : 0 < M.a (Real.exp (-t)) := lt_of_lt_of_le hca_pos hca_le
  have hr_le_r1 : Real.exp (-t) ≤ r₁ := by
    have h1 : -t ≤ Real.log r₁ := by linarith
    calc Real.exp (-t) ≤ Real.exp (Real.log r₁) := Real.exp_le_exp.mpr h1
      _ = r₁ := Real.exp_log hr₁_pos
  have hpt : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi),
      (cylPrincipalOp M u T_cut t x y) ^ 2 ≤
        4 * M_low ^ 2 *
          ((cylFieldDt u T_cut t x y) ^ 2 +
           (cylField u T_cut t x y) ^ 2 +
           (cylFieldD1 u T_cut t x y) ^ 2 +
           (cylFieldD2 u T_cut t x y) ^ 2) := by
    intro x hx y hy
    rw [cylPrincipalOp_eq_lowerOrder_of_ge M ht1 hr_Ioo.2 ha_pos.ne' hpde x y]
    have hq_mem : (Real.exp (-t), x, y) ∈ K_box := ⟨⟨(Real.exp_pos _).le, hr_le_r1⟩, hx, hy⟩
    have hnum_le :
        |M.a (Real.exp (-t)) - M.c₀ (Real.exp (-t)) - V₀ (mkVec3 (Real.exp (-t)) x y)| +
        |V₁ (mkVec3 (Real.exp (-t)) x y)| +
        |V₂ (mkVec3 (Real.exp (-t)) x y)| +
        |W (mkVec3 (Real.exp (-t)) x y)| ≤ |B_num| := by
      have h := hB_num (Real.exp (-t), x, y) hq_mem
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_abs_self B_num))
    have hdiv_le : ∀ {X : ℝ}, |X| ≤ |B_num| → |X / M.a (Real.exp (-t))| ≤ M_low := by
      intro X hX
      rw [abs_div, abs_of_pos ha_pos]
      exact (div_le_div₀ (abs_nonneg B_num) hX hca_pos hca_le).trans (le_max_right _ _)
    have hnn_0 := abs_nonneg (M.a (Real.exp (-t)) - M.c₀ (Real.exp (-t)) - V₀ (mkVec3 (Real.exp (-t)) x y))
    have hnn_1 := abs_nonneg (V₁ (mkVec3 (Real.exp (-t)) x y))
    have hnn_2 := abs_nonneg (V₂ (mkVec3 (Real.exp (-t)) x y))
    have hnn_w := abs_nonneg (W (mkVec3 (Real.exp (-t)) x y))
    have hc0_bd :
        |-((M.a (Real.exp (-t)) - M.c₀ (Real.exp (-t)) -
          V₀ (mkVec3 (Real.exp (-t)) x y)) / M.a (Real.exp (-t)))| ≤ M_low := by
      rw [abs_neg]
      exact hdiv_le (by linarith only [hnum_le, hnn_1, hnn_2, hnn_w])
    have hc1_bd : |V₁ (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))| ≤ M_low :=
      hdiv_le (by linarith only [hnum_le, hnn_0, hnn_2, hnn_w])
    have hc2_bd : |V₂ (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))| ≤ M_low :=
      hdiv_le (by linarith only [hnum_le, hnn_0, hnn_1, hnn_w])
    have hcw_bd : |W (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))| ≤ M_low :=
      hdiv_le (by linarith only [hnum_le, hnn_0, hnn_1, hnn_2])
    set d_t := cylFieldDt u T_cut t x y
    set d_0 := cylField u T_cut t x y
    set d_1 := cylFieldD1 u T_cut t x y
    set d_2 := cylFieldD2 u T_cut t x y
    have habs_sum :
        |-((M.a (Real.exp (-t)) - M.c₀ (Real.exp (-t)) -
            V₀ (mkVec3 (Real.exp (-t)) x y)) / M.a (Real.exp (-t))) * d_t -
          (V₁ (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_1 -
          (V₂ (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_2 -
          (W (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_0| ≤
        M_low * (|d_t| + |d_0| + |d_1| + |d_2|) := by
      have ht_a : |-((M.a (Real.exp (-t)) - M.c₀ (Real.exp (-t)) -
          V₀ (mkVec3 (Real.exp (-t)) x y)) / M.a (Real.exp (-t))) * d_t| ≤ M_low * |d_t| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc0_bd (abs_nonneg _)
      have h1_a : |(V₁ (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_1| ≤ M_low * |d_1| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc1_bd (abs_nonneg _)
      have h2_a : |(V₂ (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_2| ≤ M_low * |d_2| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc2_bd (abs_nonneg _)
      have hw_a : |(W (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_0| ≤ M_low * |d_0| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcw_bd (abs_nonneg _)
      have htri1 := abs_sub
        (-((M.a (Real.exp (-t)) - M.c₀ (Real.exp (-t)) -
            V₀ (mkVec3 (Real.exp (-t)) x y)) / M.a (Real.exp (-t))) * d_t -
          (V₁ (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_1 -
          (V₂ (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_2)
        ((W (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_0)
      have htri2 := abs_sub
        (-((M.a (Real.exp (-t)) - M.c₀ (Real.exp (-t)) -
            V₀ (mkVec3 (Real.exp (-t)) x y)) / M.a (Real.exp (-t))) * d_t -
          (V₁ (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_1)
        ((V₂ (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_2)
      have htri3 := abs_sub
        (-((M.a (Real.exp (-t)) - M.c₀ (Real.exp (-t)) -
            V₀ (mkVec3 (Real.exp (-t)) x y)) / M.a (Real.exp (-t))) * d_t)
        ((V₁ (mkVec3 (Real.exp (-t)) x y) / M.a (Real.exp (-t))) * d_1)
      linarith only [htri1, htri2, htri3, ht_a, h1_a, h2_a, hw_a]
    have hsq_4 : (|d_t| + |d_0| + |d_1| + |d_2|) ^ 2 ≤
        4 * (d_t ^ 2 + d_0 ^ 2 + d_1 ^ 2 + d_2 ^ 2) := by
      have h1 : 0 ≤ (|d_t| - |d_0|) ^ 2 + (|d_t| - |d_1|) ^ 2 + (|d_t| - |d_2|) ^ 2 +
          (|d_0| - |d_1|) ^ 2 + (|d_0| - |d_2|) ^ 2 + (|d_1| - |d_2|) ^ 2 := by positivity
      nlinarith only [h1, sq_abs d_t, sq_abs d_0, sq_abs d_1, sq_abs d_2]
    have hsq_lhs := pow_le_pow_left₀ (abs_nonneg _) habs_sum 2
    rw [sq_abs, mul_pow] at hsq_lhs
    calc
      _ ≤ M_low ^ 2 * (|d_t| + |d_0| + |d_1| + |d_2|) ^ 2 := hsq_lhs
      _ ≤ M_low ^ 2 * (4 * (d_t ^ 2 + d_0 ^ 2 + d_1 ^ 2 + d_2 ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq_4 (sq_nonneg M_low)
      _ = 4 * M_low ^ 2 * (d_t ^ 2 + d_0 ^ 2 + d_1 ^ 2 + d_2 ^ 2) := by ring
  have hslice : ∀ {G : ℝ → ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
        (Ioi (-Real.log r₁) ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ))) →
      Continuous (Function.uncurry (G t)) := fun hG =>
    hG.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht_gt, trivial, trivial⟩
  have hcp := hslice hc_pop
  have hcu := hslice hc_u
  have hcdt := hslice hc_dt
  have hcd1 := hslice hc_d1
  have hcd2 := hslice hc_d2
  have h2pi := Real.two_pi_pos.le
  have h_inner : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi),
      (∫ y in (0 : ℝ)..(2 * Real.pi), (cylPrincipalOp M u T_cut t x y) ^ 2) ≤
      4 * M_low ^ 2 *
        ((∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldDt u T_cut t x y) ^ 2) +
         (∫ y in (0 : ℝ)..(2 * Real.pi), (cylField u T_cut t x y) ^ 2) +
         ((∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD1 u T_cut t x y) ^ 2) +
          (∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD2 u T_cut t x y) ^ 2))) := by
    intro x hx
    have hi_p : Continuous fun y => (cylPrincipalOp M u T_cut t x y) ^ 2 :=
      (hcp.comp (continuous_const.prodMk continuous_id)).pow 2
    have hi_dt : Continuous fun y => (cylFieldDt u T_cut t x y) ^ 2 :=
      (hcdt.comp (continuous_const.prodMk continuous_id)).pow 2
    have hi_u : Continuous fun y => (cylField u T_cut t x y) ^ 2 :=
      (hcu.comp (continuous_const.prodMk continuous_id)).pow 2
    have hi_d1 : Continuous fun y => (cylFieldD1 u T_cut t x y) ^ 2 :=
      (hcd1.comp (continuous_const.prodMk continuous_id)).pow 2
    have hi_d2 : Continuous fun y => (cylFieldD2 u T_cut t x y) ^ 2 :=
      (hcd2.comp (continuous_const.prodMk continuous_id)).pow 2
    have hc_rhs_y : Continuous fun y => 4 * M_low ^ 2 *
        ((cylFieldDt u T_cut t x y) ^ 2 + (cylField u T_cut t x y) ^ 2 +
         ((cylFieldD1 u T_cut t x y) ^ 2 + (cylFieldD2 u T_cut t x y) ^ 2)) :=
      continuous_const.mul ((hi_dt.add hi_u).add (hi_d1.add hi_d2))
    have hmono := intervalIntegral.integral_mono_on h2pi
      (hi_p.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hc_rhs_y.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      fun y hy => by
        have h := hpt x hx y hy
        linarith only [h]
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsum_int :
        (∫ y in (0 : ℝ)..(2 * Real.pi),
          (cylFieldDt u T_cut t x y) ^ 2 + (cylField u T_cut t x y) ^ 2 +
            ((cylFieldD1 u T_cut t x y) ^ 2 + (cylFieldD2 u T_cut t x y) ^ 2)) =
        (∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldDt u T_cut t x y) ^ 2) +
        (∫ y in (0 : ℝ)..(2 * Real.pi), (cylField u T_cut t x y) ^ 2) +
        ((∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD1 u T_cut t x y) ^ 2) +
         (∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD2 u T_cut t x y) ^ 2)) := by
      have ha1 : IntervalIntegrable (fun y => (cylFieldDt u T_cut t x y) ^ 2 +
          (cylField u T_cut t x y) ^ 2) volume 0 (2 * Real.pi) :=
        (hi_dt.add hi_u).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
      have ha2 : IntervalIntegrable (fun y => (cylFieldD1 u T_cut t x y) ^ 2 +
          (cylFieldD2 u T_cut t x y) ^ 2) volume 0 (2 * Real.pi) :=
        (hi_d1.add hi_d2).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
      rw [intervalIntegral.integral_add ha1 ha2,
          intervalIntegral.integral_add (hi_dt.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
            (hi_u.intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
          intervalIntegral.integral_add (hi_d1.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
            (hi_d2.intervalIntegrable (μ := volume) 0 (2 * Real.pi))]
    rwa [hsum_int] at hmono
  have ho_p : Continuous fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), (cylPrincipalOp M u T_cut t x y) ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcp.pow 2) 0 (2 * Real.pi)
  have ho_dt : Continuous fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldDt u T_cut t x y) ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcdt.pow 2) 0 (2 * Real.pi)
  have ho_u : Continuous fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), (cylField u T_cut t x y) ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcu.pow 2) 0 (2 * Real.pi)
  have ho_d1 : Continuous fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD1 u T_cut t x y) ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcd1.pow 2) 0 (2 * Real.pi)
  have ho_d2 : Continuous fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD2 u T_cut t x y) ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcd2.pow 2) 0 (2 * Real.pi)
  have ho_rhs : Continuous fun x => 4 * M_low ^ 2 *
      ((∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldDt u T_cut t x y) ^ 2) +
       (∫ y in (0 : ℝ)..(2 * Real.pi), (cylField u T_cut t x y) ^ 2) +
       ((∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD1 u T_cut t x y) ^ 2) +
        (∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD2 u T_cut t x y) ^ 2))) :=
    continuous_const.mul ((ho_dt.add ho_u).add (ho_d1.add ho_d2))
  have hmono_x := intervalIntegral.integral_mono_on h2pi
    (ho_p.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (ho_rhs.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) h_inner
  rw [intervalIntegral.integral_const_mul] at hmono_x
  have hsum_x :
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldDt u T_cut t x y) ^ 2) +
        (∫ y in (0 : ℝ)..(2 * Real.pi), (cylField u T_cut t x y) ^ 2) +
        ((∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD1 u T_cut t x y) ^ 2) +
         (∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD2 u T_cut t x y) ^ 2))) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldDt u T_cut t x y) ^ 2) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (cylField u T_cut t x y) ^ 2) +
      ((∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD1 u T_cut t x y) ^ 2) +
       (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD2 u T_cut t x y) ^ 2)) := by
    have hb1 : IntervalIntegrable
        (fun x => (∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldDt u T_cut t x y) ^ 2) +
          (∫ y in (0 : ℝ)..(2 * Real.pi), (cylField u T_cut t x y) ^ 2)) volume 0 (2 * Real.pi) :=
      (ho_dt.add ho_u).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hb2 : IntervalIntegrable
        (fun x => (∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD1 u T_cut t x y) ^ 2) +
          (∫ y in (0 : ℝ)..(2 * Real.pi), (cylFieldD2 u T_cut t x y) ^ 2)) volume 0 (2 * Real.pi) :=
      (ho_d1.add ho_d2).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add hb1 hb2,
        intervalIntegral.integral_add (ho_dt.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
          (ho_u.intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
        intervalIntegral.integral_add (ho_d1.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
          (ho_d2.intervalIntegrable (μ := volume) 0 (2 * Real.pi))]
  rw [hsum_x] at hmono_x
  unfold cylL2Sq
  have hm := mul_le_mul_of_nonneg_left hmono_x
    (by positivity : (0 : ℝ) ≤ 6 * (1 / (2 * Real.pi) ^ 2))
  linarith only [hm]

/-- Factored `O(r^∞)`-flatness vanishing of the `T_inf` boundary Carleman flux: for fixed `Λ ≥ 1`,
`T_target > T_cut + 2`, and `ε > 0`, there exists `T_inf ≥ T_target` at which the boundary flux
on the RHS of `integrated_physical_carleman_estimate` is at most `ε`. -/
private lemma exists_large_T_inf_carleman_flux_le_eps (M : DegenerateHorizonModelOpData)
    {u : Vec3 → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (modelSlab3 M.r₀))
    (hu_flat : ∀ z : Vec3, z ∈ modelSlab3 M.r₀ → z 0 ≤ 0 → u z = 0)
    {r₁ κ σ c_a C_Q C_b Λ T_cut T_target ε : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt_r₀ : r₁ < M.r₀)
    (hκ_pos : 0 < κ) (hκ_half : κ < 1 / 2)
    (hca_pos : 0 < c_a) (hCQ_pos : 0 < C_Q) (hCb_pos : 0 < C_b)
    (hΛ_ge1 : 1 ≤ Λ)
    (hT_cut : -Real.log r₁ < T_cut) (hT_tar : T_cut + 2 < T_target) (hε : 0 < ε) :
    ∃ T_inf : ℝ,
      T_target ≤ T_inf ∧
      let Ψ := satWeight κ σ Λ
      let l := satSlope κ σ Λ
      let C_flux := (2 / c_a ^ 2) *
        ((Real.exp T_inf * |M.Ω₁| + C_b) ^ 2 + (Real.exp T_inf * |M.Ω₂| + C_b) ^ 2) + C_Q
      Real.exp (2 * Ψ T_inf) *
        (10 * l T_inf * cylL2Sq (cylFieldDt u T_cut T_inf) +
         (12 * (l T_inf) ^ 3 + 2 * (l T_inf) ^ 2 + 3 * l T_inf) * cylL2Sq (cylField u T_cut T_inf) +
         12 * l T_inf * C_flux *
           (cylL2Sq (cylFieldD1 u T_cut T_inf) + cylL2Sq (cylFieldD2 u T_cut T_inf))) ≤ ε := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ_ge1
  let Ψ := satWeight κ σ Λ
  let l := satSlope κ σ Λ
  let N_flat : ℕ := Nat.ceil (2 * Λ) + 3
  have hN_ge : 4 * Λ + 4 ≤ 2 * (N_flat : ℝ) := by
    have hceil : 2 * Λ ≤ (Nat.ceil (2 * Λ) : ℝ) := Nat.le_ceil (2 * Λ)
    have hcast : (N_flat : ℝ) = (Nat.ceil (2 * Λ) : ℝ) + 3 := by dsimp [N_flat]; push_cast; ring
    linarith only [hceil, hcast]
  have hOpen := isOpen_modelSlab3 M.r₀
  have hu0 := contDiffOn_pderiv3 hOpen hu 0
  have hu1 := contDiffOn_pderiv3 hOpen hu 1
  have hu2 := contDiffOn_pderiv3 hOpen hu 2
  obtain ⟨Cu, hCu_nn, hCu⟩ :=
    flat_pow_bound_of_nonpos_zero hr₁_pos hr₁_lt_r₀ N_flat hu hu_flat
  obtain ⟨Cu0, hCu0_nn, hCu0⟩ :=
    flat_pow_bound_of_nonpos_zero hr₁_pos hr₁_lt_r₀ N_flat hu0
      (fun z hz hz0 => pderiv3_zero_on_nonpos hu hu_flat 0 hz hz0)
  obtain ⟨Cu1, hCu1_nn, hCu1⟩ :=
    flat_pow_bound_of_nonpos_zero hr₁_pos hr₁_lt_r₀ N_flat hu1
      (fun z hz hz0 => pderiv3_zero_on_nonpos hu hu_flat 1 hz hz0)
  obtain ⟨Cu2, hCu2_nn, hCu2⟩ :=
    flat_pow_bound_of_nonpos_zero hr₁_pos hr₁_lt_r₀ N_flat hu2
      (fun z hz hz0 => pderiv3_zero_on_nonpos hu hu_flat 2 hz hz0)
  let C_flat : ℝ := Cu + r₁ * Cu0 + Cu1 + Cu2 + 1
  have hCf_pos : 0 < C_flat := by dsimp [C_flat]; positivity
  let K_tail : ℝ :=
    Real.exp (2 * Ψ T_cut - 4 * Λ * T_cut) *
      ((20 * Λ + 96 * Λ ^ 3 + 8 * Λ ^ 2 + 6 * Λ) +
       48 * Λ * ((4 / c_a ^ 2) * (|M.Ω₁| ^ 2 + |M.Ω₂| ^ 2 + 2 * C_b ^ 2) + C_Q)) *
      C_flat ^ 2
  have hKt_pos : 0 < K_tail := by dsimp [K_tail]; positivity
  let T_inf : ℝ := max T_target (max 1 ((1 / 2 : ℝ) * Real.log (K_tail / ε) + 1))
  have hT_inf_tar : T_target ≤ T_inf := le_max_left _ _
  have hT_inf_ge1 : 1 ≤ T_inf := (le_max_left _ _).trans (le_max_right _ _)
  have hT_inf_log : (1 / 2 : ℝ) * Real.log (K_tail / ε) + 1 ≤ T_inf :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hT_le : T_cut ≤ T_inf := by linarith
  refine ⟨T_inf, hT_inf_tar, ?_⟩
  dsimp only
  set C_flux := (2 / c_a ^ 2) *
    ((Real.exp T_inf * |M.Ω₁| + C_b) ^ 2 + (Real.exp T_inf * |M.Ω₂| + C_b) ^ 2) + C_Q
  set r_inf := Real.exp (-T_inf)
  have hr_inf_mem : r_inf ∈ Icc 0 r₁ := by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    have h1 : -T_inf ≤ Real.log r₁ := by linarith
    calc r_inf ≤ Real.exp (Real.log r₁) := Real.exp_le_exp.mpr h1
      _ = r₁ := Real.exp_log hr₁_pos
  have hev1 : cylCutoff T_cut =ᶠ[𝓝 T_inf] fun _ => (1 : ℝ) :=
    cylCutoff_eventually_one (by linarith)
  have hχ1 : cylCutoff T_cut T_inf = 1 := hev1.eq_of_nhds
  have hdχ0 : deriv (cylCutoff T_cut) T_inf = 0 := by
    have hd : deriv (cylCutoff T_cut) =ᶠ[𝓝 T_inf] fun _ => (0 : ℝ) := by
      simpa [deriv_const'] using hev1.deriv
    exact hd.eq_of_nhds
  have hrN_nn : 0 ≤ C_flat * r_inf ^ N_flat :=
    mul_nonneg hCf_pos.le (pow_nonneg (Real.exp_pos _).le _)
  have hr1Cu0_nn : 0 ≤ r₁ * Cu0 := mul_nonneg hr₁_pos.le hCu0_nn
  have hCu_le_Cf : Cu ≤ C_flat := by
    dsimp [C_flat]; linarith only [hr1Cu0_nn, hCu1_nn, hCu2_nn]
  have hCu0_le_Cf : r₁ * Cu0 ≤ C_flat := by
    dsimp [C_flat]; linarith only [hCu_nn, hCu1_nn, hCu2_nn]
  have hCu1_le_Cf : Cu1 ≤ C_flat := by
    dsimp [C_flat]; linarith only [hCu_nn, hr1Cu0_nn, hCu2_nn]
  have hCu2_le_Cf : Cu2 ≤ C_flat := by
    dsimp [C_flat]; linarith only [hCu_nn, hr1Cu0_nn, hCu1_nn]
  have hl2_u : cylL2Sq (cylField u T_cut T_inf) ≤ (C_flat * r_inf ^ N_flat) ^ 2 := by
    refine cylL2Sq_le_of_abs_le hrN_nn fun x hx y hy => ?_
    unfold cylField; rw [hχ1, one_mul]
    exact (hCu r_inf hr_inf_mem x hx y hy).trans
      (mul_le_mul_of_nonneg_right hCu_le_Cf (pow_nonneg (Real.exp_pos _).le _))
  have hl2_dt : cylL2Sq (cylFieldDt u T_cut T_inf) ≤ (C_flat * r_inf ^ N_flat) ^ 2 := by
    refine cylL2Sq_le_of_abs_le hrN_nn fun x hx y hy => ?_
    unfold cylFieldDt; dsimp only; rw [hdχ0, hχ1, zero_mul, zero_add, one_mul]
    rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul hr_inf_mem.2 (hCu0 r_inf hr_inf_mem x hx y hy)
      (abs_nonneg _) hr₁_pos.le
    have hrw : r₁ * (Cu0 * r_inf ^ N_flat) = (r₁ * Cu0) * r_inf ^ N_flat := by ring
    rw [hrw] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCu0_le_Cf (pow_nonneg (Real.exp_pos _).le _))
  have hl2_d1 : cylL2Sq (cylFieldD1 u T_cut T_inf) ≤ (C_flat * r_inf ^ N_flat) ^ 2 := by
    refine cylL2Sq_le_of_abs_le hrN_nn fun x hx y hy => ?_
    unfold cylFieldD1; rw [hχ1, one_mul]
    exact (hCu1 r_inf hr_inf_mem x hx y hy).trans
      (mul_le_mul_of_nonneg_right hCu1_le_Cf (pow_nonneg (Real.exp_pos _).le _))
  have hl2_d2 : cylL2Sq (cylFieldD2 u T_cut T_inf) ≤ (C_flat * r_inf ^ N_flat) ^ 2 := by
    refine cylL2Sq_le_of_abs_le hrN_nn fun x hx y hy => ?_
    unfold cylFieldD2; rw [hχ1, one_mul]
    exact (hCu2 r_inf hr_inf_mem x hx y hy).trans
      (mul_le_mul_of_nonneg_right hCu2_le_Cf (pow_nonneg (Real.exp_pos _).le _))
  obtain ⟨hl_pos_inf, hl_lt2Λ_inf, _⟩ :=
    satSlope_global_bounds (σ := σ) hκ_pos hκ_half hΛ_pos T_inf
  have hl3_le : (l T_inf) ^ 3 ≤ 8 * Λ ^ 3 := by
    have h := pow_le_pow_left₀ hl_pos_inf.le hl_lt2Λ_inf.le 3
    linarith only [h]
  have hl2_le : (l T_inf) ^ 2 ≤ 4 * Λ ^ 2 := by
    have h := pow_le_pow_left₀ hl_pos_inf.le hl_lt2Λ_inf.le 2
    linarith only [h]
  have hCflux_le :
      C_flux ≤ ((4 / c_a ^ 2) * (|M.Ω₁| ^ 2 + |M.Ω₂| ^ 2 + 2 * C_b ^ 2) + C_Q) *
        Real.exp (2 * T_inf) := by
    have hexp2_eq : (Real.exp T_inf) ^ 2 = Real.exp (2 * T_inf) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hexp2_ge1 : 1 ≤ Real.exp (2 * T_inf) := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (2 * T_inf) := Real.exp_le_exp.mpr (by linarith)
    have hsq1 : (Real.exp T_inf * |M.Ω₁| + C_b) ^ 2 ≤
        2 * (|M.Ω₁| ^ 2 + C_b ^ 2) * Real.exp (2 * T_inf) := by
      have ha : 0 ≤ (Real.exp T_inf * |M.Ω₁| - C_b) ^ 2 := sq_nonneg _
      have hb : C_b ^ 2 ≤ C_b ^ 2 * Real.exp (2 * T_inf) := by
        nlinarith only [hexp2_ge1, sq_nonneg C_b]
      nlinarith only [ha, hb, hexp2_eq]
    have hsq2 : (Real.exp T_inf * |M.Ω₂| + C_b) ^ 2 ≤
        2 * (|M.Ω₂| ^ 2 + C_b ^ 2) * Real.exp (2 * T_inf) := by
      have ha : 0 ≤ (Real.exp T_inf * |M.Ω₂| - C_b) ^ 2 := sq_nonneg _
      have hb : C_b ^ 2 ≤ C_b ^ 2 * Real.exp (2 * T_inf) := by
        nlinarith only [hexp2_ge1, sq_nonneg C_b]
      nlinarith only [ha, hb, hexp2_eq]
    have hcQ_e : C_Q ≤ C_Q * Real.exp (2 * T_inf) := by
      nlinarith only [hexp2_ge1, hCQ_pos]
    have hsum_sq := mul_le_mul_of_nonneg_left (add_le_add hsq1 hsq2)
      (by positivity : 0 ≤ 2 / c_a ^ 2)
    have hrw_c :
        (2 / c_a ^ 2) * (2 * (|M.Ω₁| ^ 2 + C_b ^ 2) * Real.exp (2 * T_inf) +
          2 * (|M.Ω₂| ^ 2 + C_b ^ 2) * Real.exp (2 * T_inf)) =
        (4 / c_a ^ 2) * (|M.Ω₁| ^ 2 + |M.Ω₂| ^ 2 + 2 * C_b ^ 2) * Real.exp (2 * T_inf) := by ring
    rw [hrw_c] at hsum_sq
    dsimp [C_flux]
    linarith only [hsum_sq, hcQ_e]
  have hCflux_nn : 0 ≤ C_flux := by dsimp [C_flux]; positivity
  have hΨ_ub : 2 * Ψ T_inf ≤ (2 * Ψ T_cut - 4 * Λ * T_cut) + 4 * Λ * T_inf := by
    have hw := satWeight_sub_le (κ := κ) (σ := σ) hκ_pos hκ_half hΛ_pos hT_le
    dsimp [Ψ]; linarith only [hw]
  have hr_pow_eq : (r_inf ^ N_flat) ^ 2 = Real.exp (-(2 * (N_flat : ℝ) * T_inf)) := by
    dsimp [r_inf]
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hbrack_le :
      10 * l T_inf * cylL2Sq (cylFieldDt u T_cut T_inf) +
        (12 * (l T_inf) ^ 3 + 2 * (l T_inf) ^ 2 + 3 * l T_inf) * cylL2Sq (cylField u T_cut T_inf) +
        12 * l T_inf * C_flux *
          (cylL2Sq (cylFieldD1 u T_cut T_inf) + cylL2Sq (cylFieldD2 u T_cut T_inf)) ≤
      (((20 * Λ + 96 * Λ ^ 3 + 8 * Λ ^ 2 + 6 * Λ) +
        48 * Λ * ((4 / c_a ^ 2) * (|M.Ω₁| ^ 2 + |M.Ω₂| ^ 2 + 2 * C_b ^ 2) + C_Q)) *
       C_flat ^ 2) * Real.exp (2 * T_inf) * Real.exp (-(2 * (N_flat : ℝ) * T_inf)) := by
    have hexp2_ge1 : 1 ≤ Real.exp (2 * T_inf) := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (2 * T_inf) := Real.exp_le_exp.mpr (by linarith)
    set S_r := (C_flat * r_inf ^ N_flat) ^ 2
    have hSr_nn : 0 ≤ S_r := sq_nonneg _
    have hSr_eq : S_r = C_flat ^ 2 * Real.exp (-(2 * (N_flat : ℝ) * T_inf)) := by
      dsimp [S_r]; rw [mul_pow, hr_pow_eq]
    have ht1 : 10 * l T_inf * cylL2Sq (cylFieldDt u T_cut T_inf) ≤
        20 * Λ * Real.exp (2 * T_inf) * S_r := by
      have h1 : 10 * l T_inf * cylL2Sq (cylFieldDt u T_cut T_inf) ≤ (20 * Λ) * S_r := by
        calc 10 * l T_inf * cylL2Sq (cylFieldDt u T_cut T_inf)
            ≤ 10 * l T_inf * S_r := mul_le_mul_of_nonneg_left hl2_dt (by positivity)
          _ ≤ (20 * Λ) * S_r := mul_le_mul_of_nonneg_right (by linarith [hl_lt2Λ_inf]) hSr_nn
      have h2 : (20 * Λ) * S_r ≤ 20 * Λ * Real.exp (2 * T_inf) * S_r := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp2_ge1 (by positivity : 0 ≤ 20 * Λ)) hSr_nn
        linarith only [hm]
      exact h1.trans h2
    have ht2 : (12 * (l T_inf) ^ 3 + 2 * (l T_inf) ^ 2 + 3 * l T_inf) *
        cylL2Sq (cylField u T_cut T_inf) ≤
        (96 * Λ ^ 3 + 8 * Λ ^ 2 + 6 * Λ) * Real.exp (2 * T_inf) * S_r := by
      have h1 : (12 * (l T_inf) ^ 3 + 2 * (l T_inf) ^ 2 + 3 * l T_inf) *
          cylL2Sq (cylField u T_cut T_inf) ≤ (96 * Λ ^ 3 + 8 * Λ ^ 2 + 6 * Λ) * S_r := by
        calc (12 * (l T_inf) ^ 3 + 2 * (l T_inf) ^ 2 + 3 * l T_inf) * cylL2Sq (cylField u T_cut T_inf)
            ≤ (12 * (l T_inf) ^ 3 + 2 * (l T_inf) ^ 2 + 3 * l T_inf) * S_r :=
              mul_le_mul_of_nonneg_left hl2_u (by positivity)
          _ ≤ (96 * Λ ^ 3 + 8 * Λ ^ 2 + 6 * Λ) * S_r :=
              mul_le_mul_of_nonneg_right (by linarith [hl3_le, hl2_le, hl_lt2Λ_inf]) hSr_nn
      have h2 : (96 * Λ ^ 3 + 8 * Λ ^ 2 + 6 * Λ) * S_r ≤
          (96 * Λ ^ 3 + 8 * Λ ^ 2 + 6 * Λ) * Real.exp (2 * T_inf) * S_r := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp2_ge1
            (by positivity : 0 ≤ 96 * Λ ^ 3 + 8 * Λ ^ 2 + 6 * Λ)) hSr_nn
        linarith only [hm]
      exact h1.trans h2
    have ht3 : 12 * l T_inf * C_flux *
        (cylL2Sq (cylFieldD1 u T_cut T_inf) + cylL2Sq (cylFieldD2 u T_cut T_inf)) ≤
        48 * Λ * (((4 / c_a ^ 2) * (|M.Ω₁| ^ 2 + |M.Ω₂| ^ 2 + 2 * C_b ^ 2) + C_Q) *
          Real.exp (2 * T_inf)) * S_r := by
      have hd12 : cylL2Sq (cylFieldD1 u T_cut T_inf) + cylL2Sq (cylFieldD2 u T_cut T_inf) ≤
          2 * S_r := by linarith only [hl2_d1, hl2_d2]
      have hm1 := mul_le_mul_of_nonneg_left hd12
        (mul_nonneg (by positivity : 0 ≤ 12 * l T_inf) hCflux_nn)
      have hm2 : 12 * l T_inf * C_flux * (2 * S_r) = (24 * l T_inf * S_r) * C_flux := by ring
      rw [hm2] at hm1
      have hm3 := mul_le_mul
        (mul_le_mul_of_nonneg_right
          (by linarith [hl_lt2Λ_inf] : 24 * l T_inf ≤ 48 * Λ) hSr_nn)
        hCflux_le hCflux_nn (by positivity)
      have hrw : 48 * Λ * S_r *
          (((4 / c_a ^ 2) * (|M.Ω₁| ^ 2 + |M.Ω₂| ^ 2 + 2 * C_b ^ 2) + C_Q) *
            Real.exp (2 * T_inf)) =
          48 * Λ * (((4 / c_a ^ 2) * (|M.Ω₁| ^ 2 + |M.Ω₂| ^ 2 + 2 * C_b ^ 2) + C_Q) *
            Real.exp (2 * T_inf)) * S_r := by ring
      rw [hrw] at hm3
      exact hm1.trans hm3
    have hsum_t := add_le_add (add_le_add ht1 ht2) ht3
    rw [hSr_eq] at hsum_t
    linarith only [hsum_t]
  have hexpΨ_le : Real.exp (2 * Ψ T_inf) ≤
      Real.exp (2 * Ψ T_cut - 4 * Λ * T_cut) * Real.exp (4 * Λ * T_inf) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hΨ_ub
  have hbrack_nn : 0 ≤
      10 * l T_inf * cylL2Sq (cylFieldDt u T_cut T_inf) +
        (12 * (l T_inf) ^ 3 + 2 * (l T_inf) ^ 2 + 3 * l T_inf) * cylL2Sq (cylField u T_cut T_inf) +
        12 * l T_inf * C_flux *
          (cylL2Sq (cylFieldD1 u T_cut T_inf) + cylL2Sq (cylFieldD2 u T_cut T_inf)) := by
    have h1 := cylL2Sq_nonneg (cylFieldDt u T_cut T_inf)
    have h2 := cylL2Sq_nonneg (cylField u T_cut T_inf)
    have h3 := cylL2Sq_nonneg (cylFieldD1 u T_cut T_inf)
    have h4 := cylL2Sq_nonneg (cylFieldD2 u T_cut T_inf)
    positivity
  have hprod := mul_le_mul hexpΨ_le hbrack_le hbrack_nn (by positivity)
  have hK_rew :
      (Real.exp (2 * Ψ T_cut - 4 * Λ * T_cut) * Real.exp (4 * Λ * T_inf)) *
        ((((20 * Λ + 96 * Λ ^ 3 + 8 * Λ ^ 2 + 6 * Λ) +
           48 * Λ * ((4 / c_a ^ 2) * (|M.Ω₁| ^ 2 + |M.Ω₂| ^ 2 + 2 * C_b ^ 2) + C_Q)) *
          C_flat ^ 2) * Real.exp (2 * T_inf) * Real.exp (-(2 * (N_flat : ℝ) * T_inf))) =
      K_tail * Real.exp ((4 * Λ + 2 - 2 * (N_flat : ℝ)) * T_inf) := by
    dsimp [K_tail]
    have hexp_comb :
        Real.exp (4 * Λ * T_inf) * Real.exp (2 * T_inf) * Real.exp (-(2 * (N_flat : ℝ) * T_inf)) =
        Real.exp ((4 * Λ + 2 - 2 * (N_flat : ℝ)) * T_inf) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      (Real.exp (2 * Ψ T_cut - 4 * Λ * T_cut) * Real.exp (4 * Λ * T_inf)) *
          ((((20 * Λ + 96 * Λ ^ 3 + 8 * Λ ^ 2 + 6 * Λ) +
             48 * Λ * ((4 / c_a ^ 2) * (|M.Ω₁| ^ 2 + |M.Ω₂| ^ 2 + 2 * C_b ^ 2) + C_Q)) *
            C_flat ^ 2) * Real.exp (2 * T_inf) * Real.exp (-(2 * (N_flat : ℝ) * T_inf)))
          = Real.exp (2 * Ψ T_cut - 4 * Λ * T_cut) *
              ((20 * Λ + 96 * Λ ^ 3 + 8 * Λ ^ 2 + 6 * Λ) +
               48 * Λ * ((4 / c_a ^ 2) * (|M.Ω₁| ^ 2 + |M.Ω₂| ^ 2 + 2 * C_b ^ 2) + C_Q)) *
              C_flat ^ 2 *
              (Real.exp (4 * Λ * T_inf) * Real.exp (2 * T_inf) *
                Real.exp (-(2 * (N_flat : ℝ) * T_inf))) := by ring
      _ = _ := by rw [hexp_comb]
  rw [hK_rew] at hprod
  have hexp_decay : Real.exp ((4 * Λ + 2 - 2 * (N_flat : ℝ)) * T_inf) ≤
      Real.exp (-2 * T_inf) := by
    apply Real.exp_le_exp.mpr
    have hcoef : 4 * Λ + 2 - 2 * (N_flat : ℝ) ≤ -2 := by linarith only [hN_ge]
    have hT_nn : 0 ≤ T_inf := by linarith only [hT_inf_ge1]
    nlinarith only [hcoef, hT_nn]
  have hexp_eps : K_tail * Real.exp (-2 * T_inf) ≤ ε := by
    have h1 : -2 * T_inf ≤ -Real.log (K_tail / ε) := by linarith only [hT_inf_log]
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_neg, Real.exp_log (div_pos hKt_pos hε), inv_div] at h2
    have hm := mul_le_mul_of_nonneg_left h2 hKt_pos.le
    have hs : K_tail * (ε / K_tail) = ε := mul_div_cancel₀ ε hKt_pos.ne'
    rwa [hs] at hm
  exact hprod.trans ((mul_le_mul_of_nonneg_left hexp_decay hKt_pos.le).trans hexp_eps)

/-- **Theorem (`Claim 3(i)`) — Diophantine-Free Saturated Carleman Unique Continuation in the
Subcritical Twist Regime (`ℬ < 1`)**:
for every `M : DegenerateHorizonModelOpData` with `M.Ω₁ ≠ 0`, `Irrational (M.Ω₂ / M.Ω₁)`, and
`M.twistRatioSq < 1`, and for arbitrary smooth `(2π, 2π)`-periodic lower-order coefficients
`V₀, V₁, V₂, W`, every smooth `(2π, 2π)`-periodic `O(r^∞)`-flat solution `u` of
`(P₀ + V₀ r ∂_r + V₁ ∂_{φ₁} + V₂ ∂_{φ₂} + W) u = 0` on `modelPosSlab3 M.r₀` vanishes identically
on `modelPosSlab3 r_final` for some `r_final ∈ Ioc 0 M.r₀`. -/
theorem subcritical_model_unique_continuation3 :
    ∀ (M : DegenerateHorizonModelOpData),
      M.Ω₁ ≠ 0 →
      Irrational (M.Ω₂ / M.Ω₁) →
      M.twistRatioSq < 1 →
      ∀ (V₀ V₁ V₂ W u : Vec3 → ℝ),
        ContDiffOn ℝ (⊤ : ℕ∞) V₀ (modelSlab3 M.r₀) →
        ContDiffOn ℝ (⊤ : ℕ∞) V₁ (modelSlab3 M.r₀) →
        ContDiffOn ℝ (⊤ : ℕ∞) V₂ (modelSlab3 M.r₀) →
        ContDiffOn ℝ (⊤ : ℕ∞) W (modelSlab3 M.r₀) →
        ContDiffOn ℝ (⊤ : ℕ∞) u (modelSlab3 M.r₀) →
        IsPeriodicT2_3 V₀ →
        IsPeriodicT2_3 V₁ →
        IsPeriodicT2_3 V₂ →
        IsPeriodicT2_3 W →
        IsPeriodicT2_3 u →
        (∀ z : Vec3, z ∈ modelSlab3 M.r₀ → z 0 ≤ 0 → u z = 0) →
        (∀ z ∈ modelPosSlab3 M.r₀,
          M.applyP0 u z +
            V₀ z * (z 0) * pderiv3 0 u z +
            V₁ z * pderiv3 1 u z +
            V₂ z * pderiv3 2 u z +
            W z * u z = 0) →
        ∃ r₁ ∈ Ioc (0 : ℝ) M.r₀, ∀ z ∈ modelPosSlab3 r₁, u z = 0 := by
  intro M hΩ₁ hIrr hsub V₀ V₁ V₂ W u hV₀ hV₁ hV₂ hW hu _hperV₀ _hperV₁ _hperV₂ _hperW hperu hu_flat hpde
  obtain ⟨r₁, δ, κ, σ, c_a, c_q, C_Q, C_b, c_D', c_Q', C_Dp,
    hr₁_pos, hr₁_half, hδ_pos, hδ_lt_4κ, h4κ_lt2, hκ_pos, hκ_half, hσ_gt2, hκσ_lt1,
    hca_pos, hcq_pos, hCQ_pos, hCb_pos, hcD_pos, hcQ_pos, _hCDp_pos, hcal⟩ :=
    M.exists_subcritical_collar_calibration hsub
  have hδ_lt2 : δ < 2 := hδ_lt_4κ.trans h4κ_lt2
  let c_3 : ℝ := min (4 * κ - δ) (δ / 2)
  have hc3_pos : 0 < c_3 := lt_min (sub_pos.mpr hδ_lt_4κ) (half_pos hδ_pos)
  have hc3_le1 : c_3 ≤ 4 * κ - δ := min_le_left _ _
  have hc3_le2 : c_3 ≤ δ / 2 := min_le_right _ _
  let α₀ : ℝ := min (δ / 8) (min (c_3 / 8) (min (c_D' / 16) (c_Q' * c_q / 4)))
  have hα0_pos : 0 < α₀ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hα0_le_δ : α₀ ≤ δ / 8 := min_le_left _ _
  have hα0_le_c3 : α₀ ≤ c_3 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hα0_le_cD : α₀ ≤ c_D' / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα0_le_cQ : α₀ ≤ c_Q' * c_q / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let T_cut : ℝ := -Real.log r₁ + 1
  have hT_cut : -Real.log r₁ < T_cut := by dsimp [T_cut]; linarith
  have hr₁_lt_r₀ : r₁ < M.r₀ := by linarith [M.hr₀]
  obtain ⟨M_low, _hMlow_ge1, hpop_l2_le⟩ :=
    lower_order_cylPrincipalOp_l2_bound M hV₀ hV₁ hV₂ hW hu hpde
      hr₁_pos hr₁_half hca_pos hT_cut (fun s hs => ⟨(hcal s hs).1, (hcal s hs).2.1⟩)
  let r_final : ℝ := Real.exp (-(T_cut + 2))
  have hr_final_pos : 0 < r_final := Real.exp_pos _
  have hr_final_lt_r1 : r_final < r₁ := by
    have h1 : -(T_cut + 2) < Real.log r₁ := by dsimp [T_cut]; linarith
    calc r_final < Real.exp (Real.log r₁) := Real.exp_lt_exp.mpr h1
      _ = r₁ := Real.exp_log hr₁_pos
  refine ⟨r_final, ⟨hr_final_pos, (hr_final_lt_r1.trans hr₁_lt_r₀).le⟩, ?_⟩
  obtain ⟨hc_u, hc_dt, hc_d1, hc_d2, hc_pop⟩ :=
    cylFields_joint_continuousOn_Ioi M hu (T_cut := T_cut) hr₁_pos hr₁_half hca_pos
      fun s hs => ⟨(hcal s hs).1, (hcal s hs).2.1⟩
  have hI_zero : ∀ T_target : ℝ, T_cut + 2 < T_target →
      ∫ t in (T_cut + 2)..T_target, cylL2Sq (cylField u T_cut t) = 0 := by
    intro T_target hT_tar
    set I_lhs := ∫ t in (T_cut + 2)..T_target, cylL2Sq (cylField u T_cut t)
    set I_rhs := 6 * ∫ t in T_cut..(T_cut + 1), cylL2Sq (cylPrincipalOp M u T_cut t)
    have hIlhs_nn : 0 ≤ I_lhs :=
      intervalIntegral.integral_nonneg hT_tar.le fun _ _ => cylL2Sq_nonneg _
    let L_thresh : ℝ :=
      max 1 (max (20 / c_3) (max (288 / (δ * c_3))
        (max (24 * C_Dp / min c_D' c_Q') (48 * M_low ^ 2 / α₀ + 1))))
    have hexp_amp : ∀ L_goal : ℝ, L_thresh ≤ L_goal →
        (α₀ / 2) * Real.exp (2 * L_goal) * I_lhs ≤ I_rhs := by
      intro L_goal hL_ge
      obtain ⟨Λ, hΛ_ge1, _, hslope_ge, hjump⟩ :=
        exists_saturated_record_jump_scale M hΩ₁ hIrr (r₁ := r₁) (T_cut := T_cut) (L_goal := L_goal)
          hδ_pos hκ_pos hκ_half hσ_gt2 hκσ_lt1 hcq_pos hCb_pos hcD_pos hcQ_pos hT_cut.le
          (fun t ht => ⟨(hcal t ht).2.2.1, lt_of_lt_of_le hca_pos (hcal t ht).2.1,
            (hcal t ht).2.2.2.1, (hcal t ht).2.2.2.2.1,
            fun m₁ m₂ => ((hcal t ht).2.2.2.2.2 m₁ m₂).2.2.1⟩)
      have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ_ge1
      let Ψ := satWeight κ σ Λ
      let l := satSlope κ σ Λ
      have hΨ_cont : Continuous Ψ :=
        continuous_iff_continuousAt.mpr fun s => (hasDerivAt_satWeight hκ_pos.ne' hΛ_pos s).continuousAt
      have hl_cont : Continuous l :=
        continuous_iff_continuousAt.mpr fun s => (hasDerivAt_satSlope hΛ_pos s).continuousAt
      have hexpΨ_cont : Continuous fun s => Real.exp (2 * Ψ s) :=
        Real.continuous_exp.comp (continuous_const.mul hΨ_cont)
      have hL_le_l : L_thresh ≤ l T_cut := hL_ge.trans hslope_ge
      have hl_ge1 : 1 ≤ l T_cut := (le_max_left _ _).trans hL_le_l
      have hl_ge20 : 20 / c_3 ≤ l T_cut :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hL_le_l
      have hl_ge288 : 288 / (δ * c_3) ≤ l T_cut :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_le_l
      have hl_geDp : 24 * C_Dp / min c_D' c_Q' ≤ l T_cut :=
        ((le_max_left _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL_le_l
      have hl_ge_low : 48 * M_low ^ 2 / α₀ ≤ l T_cut := by
        have h : 48 * M_low ^ 2 / α₀ + 1 ≤ l T_cut :=
          ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL_le_l
        linarith only [h]
      have h_eps :
          (α₀ / 2) * (Real.exp (2 * Ψ (T_cut + 1)) * Real.exp (2 * L_goal)) * I_lhs ≤
            Real.exp (2 * Ψ (T_cut + 1)) * I_rhs := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨T_inf, hT_inf_tar, hflux_eps⟩ :=
          exists_large_T_inf_carleman_flux_le_eps M hu hu_flat
            (κ := κ) (σ := σ) (Λ := Λ) (T_cut := T_cut) (T_target := T_target) (ε := ε)
            hr₁_pos hr₁_lt_r₀ hκ_pos hκ_half hca_pos hCQ_pos hCb_pos hΛ_ge1 hT_cut hT_tar hε
        have hT_le : T_cut ≤ T_inf := by linarith
        have hT1_le : T_cut + 1 ≤ T_inf := by linarith
        have hT2_le : T_cut + 2 ≤ T_inf := by linarith
        have hint_est := integrated_physical_carleman_estimate M hu hperu
          hr₁_pos hr₁_half hδ_pos hδ_lt2 hκ_pos hκ_half hca_pos hcq_pos hCQ_pos hCb_pos
          hcD_pos hcQ_pos hc3_pos hc3_le1 hc3_le2
          hα0_le_δ hα0_le_c3 hα0_le_cD hα0_le_cQ hα0_pos
          hΛ_ge1 hT_cut hT_le hl_ge1 hl_ge20 hl_ge288 hl_geDp hcal hjump
        let g_L : ℝ → ℝ := fun t =>
          α₀ * Real.exp (2 * Ψ t) *
            (l t * cylL2Sq (cylFieldDt u T_cut t) +
             (l t) ^ 3 * cylL2Sq (cylField u T_cut t) +
             l t * (cylL2Sq (cylFieldD1 u T_cut t) + cylL2Sq (cylFieldD2 u T_cut t)))
        let g_R : ℝ → ℝ := fun t =>
          6 * Real.exp (2 * Ψ t) * cylL2Sq (cylPrincipalOp M u T_cut t)
        have hgL_cont : ContinuousOn g_L (Icc T_cut T_inf) := by
          have h1 := continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_dt
          have h2 := continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_u
          have h3 := continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_d1
          have h4 := continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_d2
          exact (continuousOn_const.mul hexpΨ_cont.continuousOn).mul
            (((hl_cont.continuousOn.mul h1).add ((hl_cont.pow 3).continuousOn.mul h2)).add
              (hl_cont.continuousOn.mul (h3.add h4)))
        have hgR_cont : ContinuousOn g_R (Icc T_cut T_inf) :=
          (continuousOn_const.mul hexpΨ_cont.continuousOn).mul
            (continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_pop)
        have hgL_nn : ∀ t : ℝ, 0 ≤ g_L t := fun t => by
          have hlp_t : 0 < l t := (satSlope_global_bounds (σ := σ) hκ_pos hκ_half hΛ_pos t).1
          dsimp [g_L]
          have h1 := cylL2Sq_nonneg (cylFieldDt u T_cut t)
          have h2 := cylL2Sq_nonneg (cylField u T_cut t)
          have h3 := cylL2Sq_nonneg (cylFieldD1 u T_cut t)
          have h4 := cylL2Sq_nonneg (cylFieldD2 u T_cut t)
          positivity
        have hsplit_L : (∫ t in T_cut..T_inf, g_L t) =
            (∫ t in T_cut..(T_cut + 1), g_L t) + (∫ t in (T_cut + 1)..T_inf, g_L t) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_of_Icc (by linarith) (hgL_cont.mono (Icc_subset_Icc le_rfl hT1_le)))
            (intervalIntegrable_of_Icc hT1_le (hgL_cont.mono (Icc_subset_Icc (by linarith) le_rfl)))]
        have hsplit_R : (∫ t in T_cut..T_inf, g_R t) =
            (∫ t in T_cut..(T_cut + 1), g_R t) + (∫ t in (T_cut + 1)..T_inf, g_R t) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_of_Icc (by linarith) (hgR_cont.mono (Icc_subset_Icc le_rfl hT1_le)))
            (intervalIntegrable_of_Icc hT1_le (hgR_cont.mono (Icc_subset_Icc (by linarith) le_rfl)))]
        have habsorb_pt : ∀ t ∈ Icc (T_cut + 1) T_inf, g_R t ≤ (1 / 2 : ℝ) * g_L t := by
          intro t ht
          have h6 := hpop_l2_le t ht.1
          have hl_mono : l T_cut ≤ l t :=
            satSlope_monotone hκ_pos hκ_half hΛ_pos (by linarith [ht.1])
          have hl_t_ge1 : 1 ≤ l t := hl_ge1.trans hl_mono
          have h24_le : 24 * M_low ^ 2 ≤ (α₀ / 2) * l t := by
            have hm := (div_le_iff₀' hα0_pos).mp (hl_ge_low.trans hl_mono)
            linarith only [hm]
          have h24_le3 : 24 * M_low ^ 2 ≤ (α₀ / 2) * (l t) ^ 3 := by
            have hpow : l t ≤ (l t) ^ 3 := by nlinarith only [hl_t_ge1, sq_nonneg (l t)]
            exact h24_le.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
          have h1 := cylL2Sq_nonneg (cylFieldDt u T_cut t)
          have h2 := cylL2Sq_nonneg (cylField u T_cut t)
          have h3 := cylL2Sq_nonneg (cylFieldD1 u T_cut t)
          have h4 := cylL2Sq_nonneg (cylFieldD2 u T_cut t)
          have hsum_le :
              24 * M_low ^ 2 *
                (cylL2Sq (cylFieldDt u T_cut t) + cylL2Sq (cylField u T_cut t) +
                 (cylL2Sq (cylFieldD1 u T_cut t) + cylL2Sq (cylFieldD2 u T_cut t))) ≤
              (α₀ / 2) *
                (l t * cylL2Sq (cylFieldDt u T_cut t) +
                 (l t) ^ 3 * cylL2Sq (cylField u T_cut t) +
                 l t * (cylL2Sq (cylFieldD1 u T_cut t) + cylL2Sq (cylFieldD2 u T_cut t))) := by
            have ha := mul_le_mul_of_nonneg_right h24_le h1
            have hb := mul_le_mul_of_nonneg_right h24_le3 h2
            have hc := mul_le_mul_of_nonneg_right h24_le (add_nonneg h3 h4)
            linarith only [ha, hb, hc]
          dsimp [g_R, g_L]
          have hm := mul_le_mul_of_nonneg_left (h6.trans hsum_le) (Real.exp_pos (2 * Ψ t)).le
          linarith only [hm]
        have habsorb_int :
            (∫ t in (T_cut + 1)..T_inf, g_R t) ≤ (1 / 2 : ℝ) * (∫ t in (T_cut + 1)..T_inf, g_L t) := by
          have hint1 := intervalIntegrable_of_Icc hT1_le (hgR_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
          have hint2 := intervalIntegrable_of_Icc hT1_le (hgL_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
          have hm := intervalIntegral.integral_mono_on hT1_le hint1 (hint2.const_mul (1 / 2 : ℝ))
            habsorb_pt
          rwa [intervalIntegral.integral_const_mul] at hm
        have hL_lower :
            (α₀ / 2) * (Real.exp (2 * Ψ (T_cut + 1)) * Real.exp (2 * L_goal)) * I_lhs ≤
              (1 / 2 : ℝ) * (∫ t in (T_cut + 1)..T_inf, g_L t) := by
          have hsub1 : Icc (T_cut + 1) (T_cut + 2) ⊆ Icc T_cut T_inf :=
            Icc_subset_Icc (by linarith) hT2_le
          have hsub2 : Icc (T_cut + 2) T_target ⊆ Icc T_cut T_inf :=
            Icc_subset_Icc (by linarith) hT_inf_tar
          have hsub3 : Icc T_target T_inf ⊆ Icc T_cut T_inf :=
            Icc_subset_Icc (by linarith) le_rfl
          have hi1 := intervalIntegrable_of_Icc (by linarith) (hgL_cont.mono hsub1)
          have hi2 := intervalIntegrable_of_Icc hT_tar.le (hgL_cont.mono hsub2)
          have hi3 := intervalIntegrable_of_Icc hT_inf_tar (hgL_cont.mono hsub3)
          have hsp : (∫ t in (T_cut + 1)..T_inf, g_L t) =
              (∫ t in (T_cut + 1)..(T_cut + 2), g_L t) +
              (∫ t in (T_cut + 2)..T_target, g_L t) +
              (∫ t in T_target..T_inf, g_L t) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
                ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
          have hnn1 : 0 ≤ ∫ t in (T_cut + 1)..(T_cut + 2), g_L t :=
            intervalIntegral.integral_nonneg (by linarith) fun t _ => hgL_nn t
          have hnn3 : 0 ≤ ∫ t in T_target..T_inf, g_L t :=
            intervalIntegral.integral_nonneg hT_inf_tar fun t _ => hgL_nn t
          have hu_int : IntervalIntegrable (fun t => cylL2Sq (cylField u T_cut t)) volume
              (T_cut + 2) T_target :=
            intervalIntegrable_of_Icc hT_tar.le
              ((continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_u).mono hsub2)
          have hpt_L : ∀ t ∈ Icc (T_cut + 2) T_target,
              α₀ * (Real.exp (2 * Ψ (T_cut + 1)) * Real.exp (2 * L_goal)) *
                cylL2Sq (cylField u T_cut t) ≤ g_L t := by
            intro t ht
            have hΨ_diff : L_goal ≤ Ψ t - Ψ (T_cut + 1) := by
              have hw := satWeight_sub_ge (σ := σ) hκ_pos hκ_half hΛ_pos
                (by linarith [ht.1] : T_cut + 1 ≤ t)
              have hlm : L_goal ≤ l (T_cut + 1) :=
                hslope_ge.trans (satSlope_monotone hκ_pos hκ_half hΛ_pos (by linarith))
              have hdt : 1 ≤ t - (T_cut + 1) := by linarith [ht.1]
              have h1 : 1 * L_goal ≤ (t - (T_cut + 1)) * l (T_cut + 1) :=
                mul_le_mul hdt hlm (by linarith [hL_ge, show 1 ≤ L_thresh from le_max_left _ _])
                  (by linarith [ht.1])
              linarith only [hw, h1]
            have hexp_ge : Real.exp (2 * Ψ (T_cut + 1)) * Real.exp (2 * L_goal) ≤
                Real.exp (2 * Ψ t) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith only [hΨ_diff])
            have hl_t_ge1 : 1 ≤ (l t) ^ 3 := by
              have hm : 1 ≤ l t :=
                hl_ge1.trans (satSlope_monotone hκ_pos hκ_half hΛ_pos (by linarith [ht.1]))
              nlinarith only [hm, sq_nonneg (l t)]
            have hlp_t : 0 < l t := (satSlope_global_bounds (σ := σ) hκ_pos hκ_half hΛ_pos t).1
            have hdt_nn := cylL2Sq_nonneg (cylFieldDt u T_cut t)
            have hu_nn := cylL2Sq_nonneg (cylField u T_cut t)
            have hd1_nn := cylL2Sq_nonneg (cylFieldD1 u T_cut t)
            have hd2_nn := cylL2Sq_nonneg (cylFieldD2 u T_cut t)
            dsimp [g_L]
            have hm1 := mul_le_mul hexp_ge hl_t_ge1 zero_le_one (Real.exp_pos _).le
            have hm2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm1 hα0_pos.le) hu_nn
            have hextra : 0 ≤ α₀ * Real.exp (2 * Ψ t) *
                (l t * cylL2Sq (cylFieldDt u T_cut t) +
                 l t * (cylL2Sq (cylFieldD1 u T_cut t) + cylL2Sq (cylFieldD2 u T_cut t))) := by
              positivity
            linarith only [hm2, hextra]
          have hmono := intervalIntegral.integral_mono_on hT_tar.le
            (hu_int.const_mul (α₀ * (Real.exp (2 * Ψ (T_cut + 1)) * Real.exp (2 * L_goal))))
            hi2 hpt_L
          rw [intervalIntegral.integral_const_mul] at hmono
          dsimp [I_lhs]
          linarith only [hsp, hnn1, hnn3, hmono]
        have hR_upper :
            (∫ t in T_cut..(T_cut + 1), g_R t) ≤ Real.exp (2 * Ψ (T_cut + 1)) * I_rhs := by
          have hsub : Icc T_cut (T_cut + 1) ⊆ Icc T_cut T_inf := Icc_subset_Icc le_rfl hT1_le
          have hi_gR := intervalIntegrable_of_Icc (by linarith) (hgR_cont.mono hsub)
          have hi_pop :=
            intervalIntegrable_of_Icc (by linarith)
              ((continuousOn_cylL2Sq_of_Ioi (T_inf := T_inf) hT_cut hc_pop).mono hsub)
          have hpt_R : ∀ t ∈ Icc T_cut (T_cut + 1),
              g_R t ≤ (Real.exp (2 * Ψ (T_cut + 1)) * 6) * cylL2Sq (cylPrincipalOp M u T_cut t) := by
            intro t ht
            have hΨ_le : Ψ t ≤ Ψ (T_cut + 1) := by
              have hw := satWeight_sub_ge (σ := σ) hκ_pos hκ_half hΛ_pos ht.2
              have hlp_t : 0 < l t := (satSlope_global_bounds (σ := σ) hκ_pos hκ_half hΛ_pos t).1
              have hnn : 0 ≤ (T_cut + 1 - t) * l t := mul_nonneg (by linarith [ht.2]) hlp_t.le
              linarith only [hw, hnn]
            have hexp_le : Real.exp (2 * Ψ t) ≤ Real.exp (2 * Ψ (T_cut + 1)) :=
              Real.exp_le_exp.mpr (by linarith only [hΨ_le])
            dsimp [g_R]
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 6))
              (cylL2Sq_nonneg (cylPrincipalOp M u T_cut t))
            linarith only [hm]
          have hmono := intervalIntegral.integral_mono_on (by linarith) hi_gR
            (hi_pop.const_mul (Real.exp (2 * Ψ (T_cut + 1)) * 6)) hpt_R
          rw [intervalIntegral.integral_const_mul] at hmono
          dsimp [I_rhs]
          linarith only [hmono]
        have hnn_cut : 0 ≤ ∫ t in T_cut..(T_cut + 1), g_L t :=
          intervalIntegral.integral_nonneg (by linarith) fun t _ => hgL_nn t
        dsimp only at hflux_eps
        change (∫ t in T_cut..T_inf, g_L t) ≤ (∫ t in T_cut..T_inf, g_R t) + _ at hint_est
        linarith only [hint_est, hsplit_L, hsplit_R, hnn_cut, habsorb_int, hL_lower, hR_upper,
          hflux_eps]
      have hpos_E := Real.exp_pos (2 * Ψ (T_cut + 1))
      have hrw : (α₀ / 2) * (Real.exp (2 * Ψ (T_cut + 1)) * Real.exp (2 * L_goal)) * I_lhs =
          Real.exp (2 * Ψ (T_cut + 1)) * ((α₀ / 2) * Real.exp (2 * L_goal) * I_lhs) := by ring
      rw [hrw] at h_eps
      exact le_of_mul_le_mul_left h_eps hpos_E
    by_contra hIlhs_ne
    have hIlhs_pos : 0 < I_lhs := lt_of_le_of_ne hIlhs_nn (Ne.symm hIlhs_ne)
    let L_pick : ℝ := max L_thresh (I_rhs / (α₀ * I_lhs) + 1)
    have hL_ge_th : L_thresh ≤ L_pick := le_max_left _ _
    have hL_ge_q : I_rhs / (α₀ * I_lhs) + 1 ≤ L_pick := le_max_right _ _
    have hamp := hexp_amp L_pick hL_ge_th
    have hL_pos : 0 < L_pick := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL_ge_th)
    have hexp_gt : 2 * L_pick < Real.exp (2 * L_pick) := by
      have h := Real.add_one_lt_exp (by positivity : (2 * L_pick) ≠ 0)
      linarith
    have hprod_gt : I_rhs < (α₀ / 2) * Real.exp (2 * L_pick) * I_lhs := by
      have hαI_pos : 0 < α₀ * I_lhs := mul_pos hα0_pos hIlhs_pos
      have h1 : I_rhs + α₀ * I_lhs ≤ L_pick * (α₀ * I_lhs) := by
        have hm := mul_le_mul_of_nonneg_right hL_ge_q hαI_pos.le
        have hs : (I_rhs / (α₀ * I_lhs) + 1) * (α₀ * I_lhs) = I_rhs + α₀ * I_lhs := by
          field_simp [hαI_pos.ne']
        rwa [hs] at hm
      have h2 : (α₀ / 2) * (2 * L_pick) * I_lhs < (α₀ / 2) * Real.exp (2 * L_pick) * I_lhs :=
        mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hexp_gt (half_pos hα0_pos)) hIlhs_pos
      linarith only [h1, h2, hαI_pos]
    linarith only [hamp, hprod_gt]
  intro z₀ hz₀
  have hr₀_pos : 0 < z₀ 0 := hz₀.1
  have hr₀_lt : z₀ 0 < r_final := hz₀.2
  let t₀ : ℝ := -Real.log (z₀ 0)
  have ht₀_gt : T_cut + 2 < t₀ := by
    have hlog := Real.log_lt_log hr₀_pos hr₀_lt
    dsimp [r_final] at hlog
    rw [Real.log_exp] at hlog
    dsimp [t₀]; linarith
  let T_tar : ℝ := t₀ + 1
  have hT_tar_gt : T_cut + 2 < T_tar := by dsimp [T_tar]; linarith
  have hcyl_zero := eq_zero_on_Icc_of_integral_eq_zero hT_tar_gt
    (continuousOn_cylL2Sq_of_Ioi (T_inf := T_tar) (by linarith : -Real.log r₁ < T_cut + 2) hc_u)
    (fun _ _ => cylL2Sq_nonneg _)
    (hI_zero T_tar hT_tar_gt)
    t₀ ⟨ht₀_gt.le, by dsimp [T_tar]; linarith⟩
  have ht₀_gt_r1 : -Real.log r₁ < t₀ := by linarith
  have hcu_t0 : Continuous (Function.uncurry (cylField u T_cut t₀)) :=
    hc_u.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => ⟨ht₀_gt_r1, trivial, trivial⟩
  have hint2d_zero :
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        (cylField u T_cut t₀ x y) ^ 2 = 0 := by
    unfold cylL2Sq at hcyl_zero
    have hne : (1 / (2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hcyl_zero).resolve_left hne
  have ho_cont : Continuous fun x =>
      ∫ y in (0 : ℝ)..(2 * Real.pi), (cylField u T_cut t₀ x y) ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hcu_t0.pow 2) 0 (2 * Real.pi)
  have h_pt_box : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi),
      u (mkVec3 (z₀ 0) x y) = 0 := by
    intro x hx y hy
    have hiy_zero := eq_zero_on_Icc_of_integral_eq_zero Real.two_pi_pos ho_cont.continuousOn
      (fun _ _ => intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => sq_nonneg _)
      hint2d_zero x hx
    have hiy_cont : Continuous fun y' => (cylField u T_cut t₀ x y') ^ 2 :=
      (hcu_t0.comp (continuous_const.prodMk continuous_id)).pow 2
    have hsq0 := eq_zero_on_Icc_of_integral_eq_zero Real.two_pi_pos hiy_cont.continuousOn
      (fun _ _ => sq_nonneg _) hiy_zero y hy
    have hcf0 : cylField u T_cut t₀ x y = 0 := sq_eq_zero_iff.mp hsq0
    have hχ1 : cylCutoff T_cut t₀ = 1 :=
      (cylCutoff_eventually_one (by linarith : T_cut + 3 / 4 < t₀)).eq_of_nhds
    unfold cylField at hcf0
    have hexp_t0 : Real.exp (-t₀) = z₀ 0 := by
      dsimp [t₀]; rw [neg_neg, Real.exp_log hr₀_pos]
    rw [hχ1, one_mul, hexp_t0] at hcf0
    exact hcf0
  let k₁ : ℤ := Int.floor (z₀ 1 / (2 * Real.pi))
  let k₂ : ℤ := Int.floor (z₀ 2 / (2 * Real.pi))
  let φ₁ : ℝ := z₀ 1 - (k₁ : ℝ) * (2 * Real.pi)
  let φ₂ : ℝ := z₀ 2 - (k₂ : ℝ) * (2 * Real.pi)
  have hφ₁_mem : φ₁ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (z₀ 1 / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (z₀ 1 / (2 * Real.pi)))
    dsimp [φ₁, k₁]; constructor <;> linarith
  have hφ₂_mem : φ₂ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (z₀ 2 / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (z₀ 2 / (2 * Real.pi)))
    dsimp [φ₂, k₂]; constructor <;> linarith
  have hz_eq : z₀ = mkVec3 (z₀ 0) (φ₁ + (k₁ : ℝ) * (2 * Real.pi))
      (φ₂ + (k₂ : ℝ) * (2 * Real.pi)) := by
    ext b; fin_cases b
    · simp [mkVec3]
    · simp [φ₁, mkVec3]
    · simp [φ₂, mkVec3]
  rw [hz_eq, periodicT2_3_shift_int hperu k₁ k₂ (z₀ 0) φ₁ φ₂]
  exact h_pt_box φ₁ hφ₁_mem φ₂ hφ₂_mem

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
