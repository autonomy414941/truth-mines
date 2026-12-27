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

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
