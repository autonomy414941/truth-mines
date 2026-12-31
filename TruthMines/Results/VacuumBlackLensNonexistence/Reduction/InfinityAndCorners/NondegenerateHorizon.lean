module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.SmoothCorners
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.SpatialInfinity
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.OpenRods
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nondegenerate Horizon Fields for Seam C3 (`0 < S.κ`)

Discharges the four nondegenerate horizon fields of `InfinityAndCornersData S c1 c2`:
* `nondeg_midCont_of_data`: metric continuity at the horizon midpoint `(0, c2.e.h / 2)` via
  `WeylMap.simpleKernel_of_rodFactorization` and `c2.openRods`.
* `nondeg_midAngPos_of_data`: strict positivity `0 < WeylMap.angularDet (c2.w.g (0, c2.e.h / 2))`
  via corotating-frame block reduction of `SimpleKernel.rank` and interior positivity `c2.angularPos`.
* `nondeg_segment_of_data`: continuity of `z ↦ c2.w.g (0, z)` at both horizon endpoints
  `0` and `c2.e.h` via a resolved `(u, v) = (√ρ, t)` collar `CornerSliceModel` at each horizon pole
  together with `c2.gram_pullback_horizon_poles` and `CornerSliceModel.axis_continuousAt_of_open_cont`.
* `nondeg_currentBound_of_data`: global compact-box bounds on `(c2.w.U, c2.w.V)` combining
  `CornerSliceModel.halfDisk_currentBound` at both horizon poles with
  `nonhorizon_endpoint_currentBound` at all axis-axis corners and
  `currentBound_on_compact_of_endpoint_bounds`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners

noncomputable section

open Filter Matrix Set Topology MeasureTheory
open scoped ContDiff Manifold Matrix Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.WeylMap

/-! ## 1. Open Horizon Midpoint: Continuity and Positive Angular Determinant -/

private lemma h_pos_of_kappa_pos {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (c2 : GlobalWeylMapData S c1) (hκ : 0 < S.κ) :
    0 < c2.e.h := by
  have hne : c2.e.h ≠ 0 := mt c2.degenerate_iff.mp hκ.ne'
  exact lt_of_le_of_ne c2.length hne.symm

private lemma half_h_not_mem_endpoints {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (c2 : GlobalWeylMapData S c1) (hh : 0 < c2.e.h) :
    c2.e.h / 2 ∉ c2.e.endpoints := by
  intro hmem
  rw [Pattern.endpoints, Finset.mem_union] at hmem
  rcases hmem with hr | hl
  · have hge := (c2.ends_bounds .right (c2.e.h / 2) hr).1
    linarith
  · rw [Finset.mem_image] at hl
    obtain ⟨i, hi, heq⟩ := hl
    have hge := (c2.ends_bounds .left i hi).1
    linarith

private lemma n_half_h {e : Pattern} (hh : 0 < e.h) :
    e.n (e.h / 2) = e.generator := by
  unfold Pattern.n
  split_ifs <;> first | rfl | linarith

/-- Continuity of `c2.w.g` at the open horizon midpoint `(0, c2.e.h / 2)` for `0 < S.κ`. -/
theorem nondeg_midCont_of_data (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) (hκ : 0 < S.κ) :
    ContinuousAt c2.w.g (0, c2.e.h / 2) := by
  have hh := h_pos_of_kappa_pos c2 hκ
  have hnot := half_h_not_mem_endpoints c2 hh
  exact (WeylMap.simpleKernel_of_rodFactorization (c2.openRods (c2.e.h / 2) hnot)).continuous

/-- Strict positivity of the `2 × 2` angular determinant at `(0, c2.e.h / 2)` for `0 < S.κ`. -/
theorem nondeg_midAngPos_of_data (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) (hκ : 0 < S.κ) :
    0 < WeylMap.angularDet (c2.w.g (0, c2.e.h / 2)) := by
  have hh := h_pos_of_kappa_pos c2 hκ
  have hnot := half_h_not_mem_endpoints c2 hh
  have hsk := WeylMap.simpleKernel_of_rodFactorization (c2.openRods (c2.e.h / 2) hnot)
  rw [n_half_h hh] at hsk
  set G : Mat := c2.w.g (0, c2.e.h / 2)
  set n : Vec := c2.e.generator
  have hn0 : n 0 = 1 := c2.time
  have hpath : Tendsto (fun y : ℝ => ((y, c2.e.h / 2) : Plane)) (𝓝[>] 0) (𝓝 (0, c2.e.h / 2)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
  have hG_symm : Gᵀ = G := by
    have h_ij : ∀ a b : Fin 3, Continuous (fun M : Mat => M a b) := fun a b =>
      (continuous_apply b).comp (continuous_apply a)
    ext i j
    have hL : Tendsto (fun y : ℝ => c2.w.g (y, c2.e.h / 2) j i) (𝓝[>] 0) (𝓝 (G j i)) :=
      (h_ij j i).continuousAt.tendsto.comp (hsk.continuous.tendsto.comp hpath)
    have hR : Tendsto (fun y : ℝ => c2.w.g (y, c2.e.h / 2) i j) (𝓝[>] 0) (𝓝 (G i j)) :=
      (h_ij i j).continuousAt.tendsto.comp (hsk.continuous.tendsto.comp hpath)
    have heq : ∀ᶠ y : ℝ in 𝓝[>] 0,
        c2.w.g (y, c2.e.h / 2) j i = c2.w.g (y, c2.e.h / 2) i j := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      obtain ⟨p, hp_ext, hp_orb⟩ := c2.orbitMap_surj_open (y, c2.e.h / 2) hy
      have hsym_p : (c2.w.g (y, c2.e.h / 2))ᵀ = c2.w.g (y, c2.e.h / 2) := by
        rw [← hp_orb, c2.gram_pullback p hp_ext, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, killingGram_symm, Matrix.mul_assoc]
      exact congr_fun (congr_fun hsym_p i) j
    exact tendsto_nhds_unique (hL.congr' heq) hR
  let B : Mat := WeylMap.corotatingChange (n 1) (n 2)
  have hB_det : B.det = 1 := WeylMap.corotatingChange_det (n 1) (n 2)
  have hB_e0 : B *ᵥ ![1, 0, 0] = n := by
    ext i
    fin_cases i <;> simp [B, WeylMap.corotatingChange, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, hn0]
  let H : Mat := Bᵀ * G * B
  let d : Vec := Bᵀ *ᵥ dualVector n
  have hH_symm : Hᵀ = H := by
    dsimp only [H]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hG_symm,
      Matrix.mul_assoc]
  have hH_col0 : ∀ i : Fin 3, H i 0 = 0 := by
    have hmul : H *ᵥ ![1, 0, 0] = 0 := by
      dsimp only [H]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB_e0, hsk.ker,
        Matrix.mulVec_zero]
    intro i
    have hi := congr_fun hmul i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  have hH_row0 : ∀ j : Fin 3, H 0 j = 0 := by
    intro j
    have h := congr_fun (congr_fun hH_symm j) 0
    simpa [Matrix.transpose_apply, hH_col0 j] using h
  have hd0 : d 0 = 1 := by
    have hdot : n ⬝ᵥ dualVector n = 1 := WeylMap.dot_dualVector hsk.nonzero
    have h0 : d 0 = n ⬝ᵥ dualVector n := by
      simp [d, B, WeylMap.corotatingChange, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hn0]
    rw [h0, hdot]
  have hconj : Bᵀ * (G + Matrix.vecMulVec (dualVector n) (dualVector n)) * B =
      H + Matrix.vecMulVec d d := by
    rw [Matrix.mul_add, Matrix.add_mul]
    congr 1
    ext i j
    simp only [d, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hdet_eq : (H + Matrix.vecMulVec d d).det = WeylMap.angularDet H := by
    have h00 := hH_col0 0
    have h10 := hH_col0 1
    have h20 := hH_col0 2
    have h01 := hH_row0 1
    have h02 := hH_row0 2
    have h21 : H 2 1 = H 1 2 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hH_symm 1) 2
    rw [Matrix.det_fin_three]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, WeylMap.angularDet,
      h00, h10, h20, h01, h02, h21, hd0]
    ring
  have hang_eq : WeylMap.angularDet H = WeylMap.angularDet G := by
    unfold WeylMap.angularDet H B WeylMap.corotatingChange
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hang_ne : WeylMap.angularDet G ≠ 0 := by
    rw [← hang_eq, ← hdet_eq, ← hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hB_det]
    simpa using hsk.rank
  have hang_cont : Continuous (fun M : Mat => WeylMap.angularDet M) := by
    unfold WeylMap.angularDet
    have h : ∀ i j : Fin 3, Continuous (fun M : Mat => M i j) := fun i j =>
      (continuous_apply j).comp (continuous_apply i)
    exact ((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1))
  have hang_tend : Tendsto (fun y : ℝ => WeylMap.angularDet (c2.w.g (y, c2.e.h / 2)))
      (𝓝[>] 0) (𝓝 (WeylMap.angularDet G)) :=
    hang_cont.continuousAt.tendsto.comp (hsk.continuous.tendsto.comp hpath)
  have hang_nonneg : 0 ≤ WeylMap.angularDet G := by
    refine ge_of_tendsto hang_tend ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact (c2.angularPos (y, c2.e.h / 2) hy).2.le
  exact lt_of_le_of_ne hang_nonneg hang_ne.symm

/-! ## 2. Horizon Embedding, Axial Invariance & Pole Geometry Helpers -/

private lemma axialFlow_homeo (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) :
    ∃ φ : S.M ≃ₜ S.M, (∀ p, φ p = S.axialFlow θ₁ θ₂ p) ∧
      (∀ p, φ.symm p = S.axialFlow (-θ₁) (-θ₂) p) := by
  have hcont : ∀ a b : ℝ, Continuous (S.axialFlow a b) := fun a b =>
    S.axial_smooth.continuous.comp ((continuous_const (y := (a, b))).prodMk continuous_id)
  refine ⟨{
    toFun := S.axialFlow θ₁ θ₂
    invFun := S.axialFlow (-θ₁) (-θ₂)
    left_inv := fun p => by rw [← S.axial_add]; simp [S.axial_zero]
    right_inv := fun p => by rw [← S.axial_add]; simp [S.axial_zero]
    continuous_toFun := hcont θ₁ θ₂
    continuous_invFun := hcont (-θ₁) (-θ₂) }, fun _ => rfl, fun _ => rfl⟩

private lemma axialFlow_mem_horizonEmb_range (S : SmoothVacuumBlackHoleExterior)
    (θ₁ θ₂ : ℝ) (q : S.H) :
    ∃ q' : S.H, S.axialFlow θ₁ θ₂ (S.horizonEmb q) = S.horizonEmb q' := by
  obtain ⟨φ, hφ, hφ_symm⟩ := axialFlow_homeo S θ₁ θ₂
  have hrange_eq : Set.range S.horizonEmb = S.slice ∩ frontier S.exterior := S.horizonEmb_range
  have hmem_range : S.horizonEmb q ∈ S.slice ∩ frontier S.exterior := by
    rw [← hrange_eq]; exact ⟨q, rfl⟩
  have hslice : S.axialFlow θ₁ θ₂ (S.horizonEmb q) ∈ S.slice :=
    S.slice_axial θ₁ θ₂ _ hmem_range.1
  have himg_ext : φ '' S.exterior = S.exterior := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hφ]; exact axialFlow_mem_exterior S θ₁ θ₂ hy
    · intro hx
      refine ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
      rw [hφ_symm]; exact axialFlow_mem_exterior S (-θ₁) (-θ₂) hx
  have hfront : S.axialFlow θ₁ θ₂ (S.horizonEmb q) ∈ frontier S.exterior := by
    rw [← himg_ext, ← φ.image_frontier]
    exact ⟨S.horizonEmb q, hmem_range.2, hφ _⟩
  have hmem' : S.axialFlow θ₁ θ₂ (S.horizonEmb q) ∈ Set.range S.horizonEmb := by
    rw [hrange_eq]; exact ⟨hslice, hfront⟩
  obtain ⟨q', hq'⟩ := hmem'
  exact ⟨q', hq'.symm⟩

private lemma horizonEmb_injective (S : SmoothVacuumBlackHoleExterior) :
    Function.Injective S.horizonEmb := by
  intro q₁ q₂ h
  have h1 : S.sliceCollar.map (0, q₁) = S.sliceCollar.map (0, q₂) := by
    rw [S.sliceCollar_zero, S.sliceCollar_zero, h]
  exact congrArg Prod.snd (S.sliceCollar.embedded.isEmbedding.injective h1)

private lemma axialFlow_eq_self_of_vec_eq_zero (S : SmoothVacuumBlackHoleExterior)
    {a b : ℝ} {p : S.M} (hzero : a • S.Φ₁ p + b • S.Φ₂ p = 0) :
    ∀ θ : ℝ, S.axialFlow (a * θ) (b * θ) p = p := by
  let γ : ℝ → S.M := fun θ => S.axialFlow (a * θ) (b * θ) p
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun θ : ℝ => a * θ) :=
      (contDiff_const.mul contDiff_id).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun θ : ℝ => b * θ) :=
      (contDiff_const.mul contDiff_id).contMDiff
    exact S.axial_smooth.comp ((h1.prodMk h2).prodMk contMDiff_const)
  have hγ_add : ∀ s t : ℝ, γ (s + t) = S.axialFlow (a * s) (b * s) (γ t) := fun s t => by
    dsimp only [γ]; rw [← S.axial_add]
    rw [show a * (s + t) = a * s + a * t by ring, show b * (s + t) = b * s + b * t by ring]
  have hγ0 : γ 0 = p := by simp [γ, S.axial_zero]
  have hderiv0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) = 0 := by
    have h1 := mfderiv_axialFlow_ray S a b p
    exact h1.trans hzero
  have hloc : ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball (0 : ℝ) r, γ t = p := by
    let e := chartAt Coord5 p
    have he_open : IsOpen (γ ⁻¹' e.source) := e.open_source.preimage hγ_smooth.continuous
    have h0_mem : (0 : ℝ) ∈ γ ⁻¹' e.source := by
      show γ 0 ∈ e.source; rw [hγ0]; exact mem_chart_source Coord5 p
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp he_open 0 h0_mem
    refine ⟨r, hr_pos, fun t ht => ?_⟩
    let h : ℝ → Coord5 := fun s => e (γ s)
    have hh_diff : ∀ s ∈ Metric.ball (0 : ℝ) r, DifferentiableAt ℝ h s := fun s hs => by
      have hmd_e : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (γ s) :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p)).contMDiffAt
          (e.open_source.mem_nhds (hr_sub hs))).mdifferentiableAt (by simp)
      have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ s :=
        hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)
      exact (hmd_e.comp s hmd_γ).differentiableAt
    have hh_deriv : ∀ s ∈ Metric.ball (0 : ℝ) r, deriv h s = 0 := fun s hs => by
      have hmd_e : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (γ s) :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p)).contMDiffAt
          (e.open_source.mem_nhds (hr_sub hs))).mdifferentiableAt (by simp)
      have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ s :=
        hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)
      have hγ_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ s (1 : ℝ) = 0 := by
        have heq : (γ ∘ fun τ : ℝ => s + τ) = (S.axialFlow (a * s) (b * s) ∘ γ) := by
          funext τ; exact hγ_add s τ
        have hmd_ax : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5)
            (S.axialFlow (a * s) (b * s)) (γ 0) :=
          (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk
            contMDiff_id)).contMDiffAt.mdifferentiableAt (by simp)
        have hmd_γ0 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 :=
          hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)
        have hhd_add : HasDerivAt (fun τ : ℝ => s + τ) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add s
        have hd_add : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => s + τ) 0 (1 : ℝ) = (1 : ℝ) := by
          rw [mfderiv_eq_fderiv_apply, hhd_add.hasFDerivAt.fderiv]; simp; rfl
        have hL : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (γ ∘ fun τ : ℝ => s + τ) 0 (1 : ℝ) =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ (s + 0) (1 : ℝ) := by
          rw [mfderiv_comp_apply_model (f := γ) (g := fun τ : ℝ => s + τ)
            (by simpa using hmd_γ) hhd_add.differentiableAt.mdifferentiableAt 1, hd_add]
        have hR : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.axialFlow (a * s) (b * s) ∘ γ) 0 (1 : ℝ) = 0 := by
          rw [mfderiv_comp_apply_model (f := S.axialFlow (a * s) (b * s)) (g := γ) hmd_ax hmd_γ0 1,
            hderiv0, map_zero]
        have h0_eq : (γ ∘ fun τ : ℝ => s + τ) 0 = (S.axialFlow (a * s) (b * s) ∘ γ) 0 :=
          congrFun heq 0
        have hEqD : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (γ ∘ fun τ : ℝ => s + τ) 0 (1 : ℝ) =
            h0_eq.symm ▸ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.axialFlow (a * s) (b * s) ∘ γ) 0 (1 : ℝ) := by
          have hsub : ∀ (g₁ g₂ : ℝ → S.M) (h : g₁ = g₂),
              mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g₁ 0 (1 : ℝ) =
                (congrFun h 0).symm ▸ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g₂ 0 (1 : ℝ) := by
            rintro g₁ _ rfl; rfl
          exact hsub _ _ heq
        rw [hL, hR] at hEqD
        have hcast0 : ∀ {x y : S.M} (hxy : x = y),
            (hxy.symm ▸ (0 : TangentSpace 𝓘(ℝ, Coord5) y)) = (0 : TangentSpace 𝓘(ℝ, Coord5) x) := by
          rintro x _ rfl; rfl
        rw [hcast0 h0_eq] at hEqD
        rwa [add_zero] at hEqD
      have h1 : deriv h s = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (e ∘ γ) s (1 : ℝ) := by
        rw [mfderiv_eq_fderiv_apply]
        change deriv h s = fderiv ℝ h s 1
        rw [(hh_diff s hs).hasDerivAt.hasFDerivAt.fderiv]; simp
      rw [h1, mfderiv_comp_apply_model (f := e) (g := γ) hmd_e hmd_γ 1, hγ_d, map_zero]; rfl
    have hconst : h t = h 0 :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) r).isPreconnected
        (fun s hs => (hh_diff s hs).differentiableWithinAt)
        hh_deriv ht (Metric.mem_ball_self hr_pos)
    have hinj := congrArg e.symm hconst
    rw [e.left_inv (hr_sub ht), e.left_inv h0_mem, hγ0] at hinj
    exact hinj
  obtain ⟨r, hr_pos, hr_eq⟩ := hloc
  let U : Set ℝ := {θ : ℝ | γ θ = p}
  have hU_closed : IsClosed U := isClosed_eq hγ_smooth.continuous continuous_const
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro θ₀ hθ₀
    refine ⟨r, hr_pos, fun θ hθ => ?_⟩
    have hdiff : θ - θ₀ ∈ Metric.ball (0 : ℝ) r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hθ
    show γ θ = p
    calc γ θ = γ ((θ - θ₀) + θ₀) := by ring_nf
      _ = S.axialFlow (a * (θ - θ₀)) (b * (θ - θ₀)) (γ θ₀) := hγ_add (θ - θ₀) θ₀
      _ = S.axialFlow (a * (θ - θ₀)) (b * (θ - θ₀)) p := by rw [hθ₀]
      _ = p := hr_eq (θ - θ₀) hdiff
  have hU_univ : U = Set.univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ ⟨0, hγ0⟩
  intro θ
  show θ ∈ U
  rw [hU_univ]; trivial

private lemma tangent_of_curve_in_embedding_range
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coord5 M] [IsManifold 𝓘(ℝ, Coord5) ∞ M]
    {f : N → M} (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, X) 𝓘(ℝ, Coord5) ∞ f)
    {α : ℝ → M} {x : N} (hα : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ α 0)
    (hα0 : α 0 = f x) (hα_range : ∀ t : ℝ, α t ∈ Set.range f) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α 0 (1 : ℝ) ∈
      LinearMap.range (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Coord5) f x).toLinearMap := by
  classical
  let β : ℝ → N := fun t => if t = 0 then x else (hα_range t).choose
  have hβ0 : β 0 = x := by simp [β]
  have hfβ : f ∘ β = α := by
    funext t
    dsimp only [Function.comp_apply, β]
    split_ifs with ht
    · rw [ht, hα0]
    · exact (hα_range t).choose_spec
  have hβ_cont : ContinuousAt β 0 :=
    hf.isEmbedding.continuousAt_iff.2 (by rw [hfβ]; exact hα.continuousAt)
  have hβ_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, X) ∞ β 0 := by
    rw [ContMDiffAt.iff_comp_isImmersionAt (hf.isImmersion.isImmersionAt (β 0))]
    exact ⟨hβ_cont, by rw [hfβ]; exact hα⟩
  have hβ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, X) β 0 := hβ_sm.mdifferentiableAt (by simp)
  have hf_md : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, Coord5) f (β 0) :=
    hf.isImmersion.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Coord5) f (β 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, X) β 0 (1 : ℝ)) := by
    rw [← hfβ]
    exact mfderiv_comp_apply_model hf_md hβ_md 1
  rw [hβ0] at hcomp
  exact ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, X) β 0 (1 : ℝ), hcomp.symm⟩

private lemma horizon_form_K_Φ₁ (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q))
      (S.Φ₁ (S.horizonEmb q)) = 0 := by
  have h0 : S.horizon.map (0, q) = S.horizonEmb q := by
    rw [S.horizon_map_eq, S.station_zero]
  have hα_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞
      (fun θ : ℝ => S.axialFlow θ 0 (S.horizonEmb q)) :=
    S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)
  have hrange : ∀ θ : ℝ, S.axialFlow θ 0 (S.horizonEmb q) ∈ Set.range S.horizon.map := fun θ => by
    obtain ⟨q', hq'⟩ := axialFlow_mem_horizonEmb_range S θ 0 q
    refine ⟨(0, q'), ?_⟩
    rw [S.horizon_map_eq, S.station_zero, ← hq']
  have htan := tangent_of_curve_in_embedding_range (x := (((0 : ℝ), q) : HorizonCylinder S.H))
    S.horizon.embedded hα_sm.contMDiffAt (by simp [S.axial_zero, h0]) hrange
  rw [← S.Φ₁_gen (S.horizonEmb q)] at htan
  have h := (S.horizon.tangent_iff_normal (0, q) (S.Φ₁ (S.horizon.map (0, q)))).1
    (by rwa [h0])
  rwa [h0] at h

private lemma horizon_form_K_Φ₂ (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    S.g.form (S.horizonEmb q) (S.horizon.generator (S.horizonEmb q))
      (S.Φ₂ (S.horizonEmb q)) = 0 := by
  have h0 : S.horizon.map (0, q) = S.horizonEmb q := by
    rw [S.horizon_map_eq, S.station_zero]
  have hα_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞
      (fun θ : ℝ => S.axialFlow 0 θ (S.horizonEmb q)) :=
    S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)
  have hrange : ∀ θ : ℝ, S.axialFlow 0 θ (S.horizonEmb q) ∈ Set.range S.horizon.map := fun θ => by
    obtain ⟨q', hq'⟩ := axialFlow_mem_horizonEmb_range S 0 θ q
    refine ⟨(0, q'), ?_⟩
    rw [S.horizon_map_eq, S.station_zero, ← hq']
  have htan := tangent_of_curve_in_embedding_range (x := (((0 : ℝ), q) : HorizonCylinder S.H))
    S.horizon.embedded hα_sm.contMDiffAt (by simp [S.axial_zero, h0]) hrange
  rw [← S.Φ₂_gen (S.horizonEmb q)] at htan
  have h := (S.horizon.tangent_iff_normal (0, q) (S.Φ₂ (S.horizon.map (0, q)))).1
    (by rwa [h0])
  rwa [h0] at h

private lemma sliceCollar_normal_orth_Φ₁ (S : SmoothVacuumBlackHoleExterior) (ρ : ℝ) (q : S.H) :
    S.g.form (S.sliceCollar.map (ρ, q)) (S.sliceCollar.normal (ρ, q))
      (S.Φ₁ (S.sliceCollar.map (ρ, q))) = 0 := by
  have hα_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞
      (fun θ : ℝ => S.axialFlow θ 0 (S.sliceCollar.map (ρ, q))) :=
    S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)
  have hrange : ∀ θ : ℝ, S.axialFlow θ 0 (S.sliceCollar.map (ρ, q)) ∈
      Set.range S.sliceCollar.map := fun θ => by
    obtain ⟨q', hq'⟩ := axialFlow_mem_horizonEmb_range S θ 0 q
    exact ⟨(ρ, q'), (S.sliceCollar_axial θ 0 ρ q q' hq').symm⟩
  obtain ⟨v, hv⟩ := tangent_of_curve_in_embedding_range (x := ((ρ, q) : HorizonCylinder S.H))
    S.sliceCollar.embedded hα_sm.contMDiffAt (by simp [S.axial_zero]) hrange
  rw [← S.Φ₁_gen] at hv
  rw [← hv]
  exact S.sliceCollar.orth (ρ, q) v

private lemma sliceCollar_normal_orth_Φ₂ (S : SmoothVacuumBlackHoleExterior) (ρ : ℝ) (q : S.H) :
    S.g.form (S.sliceCollar.map (ρ, q)) (S.sliceCollar.normal (ρ, q))
      (S.Φ₂ (S.sliceCollar.map (ρ, q))) = 0 := by
  have hα_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞
      (fun θ : ℝ => S.axialFlow 0 θ (S.sliceCollar.map (ρ, q))) :=
    S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)
  have hrange : ∀ θ : ℝ, S.axialFlow 0 θ (S.sliceCollar.map (ρ, q)) ∈
      Set.range S.sliceCollar.map := fun θ => by
    obtain ⟨q', hq'⟩ := axialFlow_mem_horizonEmb_range S 0 θ q
    exact ⟨(ρ, q'), (S.sliceCollar_axial 0 θ ρ q q' hq').symm⟩
  obtain ⟨v, hv⟩ := tangent_of_curve_in_embedding_range (x := ((ρ, q) : HorizonCylinder S.H))
    S.sliceCollar.embedded hα_sm.contMDiffAt (by simp [S.axial_zero]) hrange
  rw [← S.Φ₂_gen] at hv
  rw [← hv]
  exact S.sliceCollar.orth (ρ, q) v

private lemma bezout_vec {v : ℤ × ℤ} (hv : PrimitiveLatticeVec v) :
    ∃ w : ℤ × ℤ, v.1 * w.2 - v.2 * w.1 = 1 := by
  refine ⟨(-Int.gcdB v.1 v.2, Int.gcdA v.1 v.2), ?_⟩
  have h := Int.gcd_eq_gcd_ab v.1 v.2
  have hgv : Int.gcd v.1 v.2 = 1 := hv
  rw [hgv, Nat.cast_one] at h
  dsimp only
  linarith

private lemma addCircle_eq_iff_exists_int {x y : ℝ} :
    ((x : S1) = (y : S1)) ↔ ∃ k : ℤ, x - y = k * (2 * Real.pi) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [zsmul_eq_mul] at hk; exact hk.symm
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [zsmul_eq_mul]; exact hk.symm

private def prodToCyl (S : SmoothVacuumBlackHoleExterior) : ℝ × S.H → HorizonCylinder S.H :=
  fun x => x

private def mkHC (S : SmoothVacuumBlackHoleExterior) (ρ : ℝ) (q : S.H) : HorizonCylinder S.H :=
  (ρ, q)

private lemma contMDiff_prodToCyl (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ × Vec3) ∞ (prodToCyl S) := by
  have hcast : ∀ {I₁ I₂ : ModelWithCorners ℝ (ℝ × Vec3) (ℝ × Vec3)}, I₁ = I₂ →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) I₁ ∞ (prodToCyl S) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) I₂ ∞ (prodToCyl S) := by
    rintro _ _ rfl h; exact h
  exact hcast (modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := Vec3)).symm
    (contMDiff_id (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (M := ℝ × S.H))

private lemma mfderiv_prodToCyl (S : SmoothVacuumBlackHoleExterior) (x : ℝ × S.H)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) x) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ × Vec3) (prodToCyl S) x v = v := by
  have hcast : ∀ {I₁ I₂ : ModelWithCorners ℝ (ℝ × Vec3) (ℝ × Vec3)}, I₁ = I₂ →
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) I₁ (prodToCyl S) x v = v →
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) I₂ (prodToCyl S) x v = v := by
    rintro _ _ rfl h; exact h
  exact hcast (modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := Vec3)).symm
    (by
      change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) id x v = v
      rw [mfderiv_id]; rfl)

private lemma contMDiffOn_horizonCylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : SmoothVacuumBlackHoleExterior} {f₁ : E → ℝ} {f₂ : E → S.H} {s : Set E}
    (h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f₁ s)
    (h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Vec3) ∞ f₂ s) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × Vec3) ∞ (fun x => mkHC S (f₁ x) (f₂ x)) s :=
  (contMDiff_prodToCyl S).comp_contMDiffOn (h1.prodMk h2)

private lemma hasDerivAt_prodMk {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => (f t, g t)) (f', g') x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hf.hasFDerivAt.prodMk hg.hasFDerivAt using 1
  ext <;> simp

private lemma no_torus_fixed_point_on_horizon (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (q : S.H) :
    ¬ (S.Φ₁ (S.horizonEmb q) = 0 ∧ S.Φ₂ (S.horizonEmb q) = 0) := by
  rintro ⟨h1, h2⟩
  have hfix_ax : ∀ θ₁ θ₂ : ℝ, S.axialFlow θ₁ θ₂ (S.horizonEmb q) = S.horizonEmb q := fun θ₁ θ₂ => by
    have hzero : θ₁ • S.Φ₁ (S.horizonEmb q) + θ₂ • S.Φ₂ (S.horizonEmb q) = 0 := by
      rw [h1, h2, smul_zero, smul_zero, add_zero]
    simpa using axialFlow_eq_self_of_vec_eq_zero S hzero 1
  have hfix_tg : ∀ θ₁ θ₂ : ℝ,
      torusGluedAct c1.vL_hor c1.vR_hor θ₁ θ₂ (c1.horizonHomeoRaw q) =
        c1.horizonHomeoRaw q := fun θ₁ θ₂ => by
    have h := c1.horizonHomeoRaw_equiv θ₁ θ₂ q
    rw [hfix_ax θ₁ θ₂] at h
    have hinj := horizonEmb_injective S h
    exact c1.horizonHomeoRaw.symm.injective (hinj.trans (c1.horizonHomeoRaw.symm_apply_apply q).symm)
  obtain ⟨⟨s_y, φ⟩, hy_eq⟩ := Quotient.exists_rep (c1.horizonHomeoRaw q)
  have hact : ∀ θ₁ θ₂ : ℝ, (torusGluedSetoid c1.vL_hor c1.vR_hor).r
      (s_y, (φ.1 + (θ₁ : S1), φ.2 + (θ₂ : S1))) (s_y, φ) := fun θ₁ θ₂ => by
    have h := hfix_tg θ₁ θ₂
    rw [← hy_eq] at h
    exact Quotient.exact h
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hcontrad_sub : ∀ {v w : ℤ × ℤ}, v.1 * w.2 - v.2 * w.1 = 1 →
      ¬ InCircleSubgroup v (φ.1 + (((w.1 : ℝ) * Real.pi : ℝ) : S1),
        φ.2 + (((w.2 : ℝ) * Real.pi : ℝ) : S1)) φ := by
    rintro v w hdet ⟨t, ht1, ht2⟩
    have hc1 : (((w.1 : ℝ) * Real.pi : ℝ) : S1) = (((v.1 : ℝ) * (-t) : ℝ) : S1) := by
      have h'' : (((w.1 : ℝ) * Real.pi : ℝ) : S1) + ((v.1 : ℝ) * t : S1) = 0 :=
        add_left_cancel (a := φ.1) (by simpa [add_assoc] using ht1.symm)
      rw [mul_neg, QuotientAddGroup.mk_neg]
      exact eq_neg_of_add_eq_zero_left h''
    have hc2 : (((w.2 : ℝ) * Real.pi : ℝ) : S1) = (((v.2 : ℝ) * (-t) : ℝ) : S1) := by
      have h'' : (((w.2 : ℝ) * Real.pi : ℝ) : S1) + ((v.2 : ℝ) * t : S1) = 0 :=
        add_left_cancel (a := φ.2) (by simpa [add_assoc] using ht2.symm)
      rw [mul_neg, QuotientAddGroup.mk_neg]
      exact eq_neg_of_add_eq_zero_left h''
    obtain ⟨k₁, hk₁⟩ := addCircle_eq_iff_exists_int.mp hc1
    obtain ⟨k₂, hk₂⟩ := addCircle_eq_iff_exists_int.mp hc2
    have hlin : ((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ) * Real.pi =
        ((2 * (v.1 * k₂ - v.2 * k₁) : ℤ) : ℝ) * Real.pi := by
      push_cast; linear_combination (v.1 : ℝ) * hk₂ - (v.2 : ℝ) * hk₁
    have hint : (v.1 * w.2 - v.2 * w.1 : ℤ) = 2 * (v.1 * k₂ - v.2 * k₁) := by
      exact_mod_cast mul_right_cancel₀ hpi hlin
    omega
  have hcontrad_eq : ∀ {v w : ℤ × ℤ}, v.1 * w.2 - v.2 * w.1 = 1 →
      (φ.1 + (((w.1 : ℝ) * Real.pi : ℝ) : S1),
        φ.2 + (((w.2 : ℝ) * Real.pi : ℝ) : S1)) ≠ φ := by
    intro v w hdet heq
    have h1 : (((w.1 : ℝ) * Real.pi : ℝ) : S1) = ((0 : ℝ) : S1) := by
      have h := add_left_cancel (a := φ.1) (by simpa using congrArg Prod.fst heq :
        φ.1 + (((w.1 : ℝ) * Real.pi : ℝ) : S1) = φ.1 + (0 : S1))
      simpa using h
    have h2 : (((w.2 : ℝ) * Real.pi : ℝ) : S1) = ((0 : ℝ) : S1) := by
      have h := add_left_cancel (a := φ.2) (by simpa using congrArg Prod.snd heq :
        φ.2 + (((w.2 : ℝ) * Real.pi : ℝ) : S1) = φ.2 + (0 : S1))
      simpa using h
    obtain ⟨k₁, hk₁⟩ := addCircle_eq_iff_exists_int.mp h1
    obtain ⟨k₂, hk₂⟩ := addCircle_eq_iff_exists_int.mp h2
    have hlin : ((v.1 * w.2 - v.2 * w.1 : ℤ) : ℝ) * Real.pi =
        ((2 * (v.1 * k₂ - v.2 * k₁) : ℤ) : ℝ) * Real.pi := by
      push_cast; linear_combination (v.1 : ℝ) * hk₂ - (v.2 : ℝ) * hk₁
    have hint : (v.1 * w.2 - v.2 * w.1 : ℤ) = 2 * (v.1 * k₂ - v.2 * k₁) := by
      exact_mod_cast mul_right_cancel₀ hpi hlin
    omega
  by_cases hs0 : s_y.1 = 0
  · obtain ⟨wL, hwL⟩ := bezout_vec c1.vL_hor_prim
    rcases (hact ((wL.1 : ℝ) * Real.pi) ((wL.2 : ℝ) * Real.pi)).2 with
      ⟨_, hsub⟩ | ⟨hs1, _⟩ | heq
    · exact hcontrad_sub hwL hsub
    · linarith
    · exact hcontrad_eq hwL heq
  · by_cases hs1 : s_y.1 = 1
    · obtain ⟨wR, hwR⟩ := bezout_vec c1.vR_hor_prim
      rcases (hact ((wR.1 : ℝ) * Real.pi) ((wR.2 : ℝ) * Real.pi)).2 with
        ⟨hs0', _⟩ | ⟨_, hsub⟩ | heq
      · exact hs0 hs0'
      · exact hcontrad_sub hwR hsub
      · exact hcontrad_eq hwR heq
    · rcases (hact Real.pi 0).2 with ⟨hs0', _⟩ | ⟨hs1', _⟩ | heq
      · exact hs0 hs0'
      · exact hs1 hs1'
      · have h1 : ((Real.pi : ℝ) : S1) = ((0 : ℝ) : S1) := by
          have h := add_left_cancel (a := φ.1) (by simpa using congrArg Prod.fst heq :
            φ.1 + ((Real.pi : ℝ) : S1) = φ.1 + (0 : S1))
          simpa using h
        obtain ⟨k, hk⟩ := addCircle_eq_iff_exists_int.mp h1
        have hint : (1 : ℤ) = 2 * k := by
          have hlin : ((1 : ℤ) : ℝ) * Real.pi = ((2 * k : ℤ) : ℝ) * Real.pi := by
            push_cast; linarith
          exact_mod_cast mul_right_cancel₀ hpi hlin
        omega

private lemma W_ax_ne_zero_at_pole (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    {v w : ℤ × ℤ} (hdet : v.1 * w.2 - v.2 * w.1 = 1) {q : S.H}
    (hV0 : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb q) = 0) :
    (w.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (w.2 : ℝ) • S.Φ₂ (S.horizonEmb q) ≠ 0 := by
  intro hW0
  apply no_torus_fixed_point_on_horizon S c1 q
  have hdetR : (v.1 : ℝ) * (w.2 : ℝ) - (v.2 : ℝ) * (w.1 : ℝ) = 1 := by exact_mod_cast hdet
  constructor
  · have h : ((v.1 : ℝ) * (w.2 : ℝ) - (v.2 : ℝ) * (w.1 : ℝ)) • S.Φ₁ (S.horizonEmb q) = 0 := by
      have hcomb := congrArg₂ (fun a b => (w.2 : ℝ) • a - (v.2 : ℝ) • b) hV0 hW0
      simp only [smul_zero, sub_self] at hcomb
      calc ((v.1 : ℝ) * (w.2 : ℝ) - (v.2 : ℝ) * (w.1 : ℝ)) • S.Φ₁ (S.horizonEmb q)
          = (w.2 : ℝ) • ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) -
            (v.2 : ℝ) • ((w.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (w.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) := by
            module
        _ = 0 := hcomb
    simpa [hdetR] using h
  · have h : ((v.1 : ℝ) * (w.2 : ℝ) - (v.2 : ℝ) * (w.1 : ℝ)) • S.Φ₂ (S.horizonEmb q) = 0 := by
      have hcomb := congrArg₂ (fun a b => (v.1 : ℝ) • b - (w.1 : ℝ) • a) hV0 hW0
      simp only [smul_zero, sub_self] at hcomb
      calc ((v.1 : ℝ) * (w.2 : ℝ) - (v.2 : ℝ) * (w.1 : ℝ)) • S.Φ₂ (S.horizonEmb q)
          = (v.1 : ℝ) • ((w.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (w.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) -
            (w.1 : ℝ) • ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb q)) := by
            module
        _ = 0 := hcomb
    simpa [hdetR] using h

/-! ## 3. Nonvanishing Radial Derivative `b11 (0, 0) > 0` at a Horizon Pole -/

private lemma partial_mixed_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {a b : ℝ} (hf : ContDiffAt ℝ ∞ f (a, b)) :
    deriv (fun s => deriv (fun t => f (s, t)) b) a =
      deriv (fun t => deriv (fun s => f (s, t)) a) b := by
  have hf2 : ContDiffAt ℝ 2 f (a, b) := hf.of_le (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ f (a, b) := hf2.isSymmSndFDerivAt (by norm_num)
  have hopen : ∀ᶠ z in 𝓝 (a, b), ContDiffAt ℝ 2 f z := hf2.eventually (by norm_num)
  have hev1 : (fun s => deriv (fun t => f (s, t)) b) =ᶠ[𝓝 a]
      (fun s => (fderiv ℝ f (s, b)) (0, 1)) := by
    have hs_mem : ∀ᶠ s in 𝓝 a, ContDiffAt ℝ 2 f (s, b) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hopen
    filter_upwards [hs_mem] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt b
      (hasDerivAt_prodMk (hasDerivAt_const b s) (hasDerivAt_id b))).deriv
  have hev2 : (fun t => deriv (fun s => f (s, t)) a) =ᶠ[𝓝 b]
      (fun t => (fderiv ℝ f (a, t)) (1, 0)) := by
    have ht_mem : ∀ᶠ t in 𝓝 b, ContDiffAt ℝ 2 f (a, t) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hopen
    filter_upwards [ht_mem] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt a
      (hasDerivAt_prodMk (hasDerivAt_id a) (hasDerivAt_const a t))).deriv
  have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ f) (a, b) :=
    hf2.fderiv_right (m := 1) (by norm_num)
  have hfd_diff : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (a, b)) (a, b) :=
    (hfd1.differentiableAt (by norm_num)).hasFDerivAt
  have hdL : HasDerivAt (fun s => (fderiv ℝ f (s, b)) (0, 1))
      ((fderiv ℝ (fderiv ℝ f) (a, b)) (1, 0) (0, 1)) a := by
    have h1 := hfd_diff.comp_hasDerivAt a (hasDerivAt_prodMk (hasDerivAt_id a) (hasDerivAt_const a b))
    exact (h1.clm_apply (hasDerivAt_const a ((0 : ℝ), (1 : ℝ)))).congr_deriv (by rw [map_zero, add_zero])
  have hdR : HasDerivAt (fun t => (fderiv ℝ f (a, t)) (1, 0))
      ((fderiv ℝ (fderiv ℝ f) (a, b)) (0, 1) (1, 0)) b := by
    have h1 := hfd_diff.comp_hasDerivAt b (hasDerivAt_prodMk (hasDerivAt_const b a) (hasDerivAt_id b))
    exact (h1.clm_apply (hasDerivAt_const b ((1 : ℝ), (0 : ℝ)))).congr_deriv (by rw [map_zero, add_zero])
  rw [hev1.deriv_eq, hev2.deriv_eq, hdL.deriv, hdR.deriv]
  exact hsymm.eq (1, 0) (0, 1)

private lemma b11_pos_at_pole (S : SmoothVacuumBlackHoleExterior)
    {v : ℤ × ℤ} {γ_loc : ℝ → S.H} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_loc (Ioo (-ε₀) ε₀))
    (hγ_pole : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_loc 0)) +
      (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_loc 0)) = 0)
    (hγ_unit : S.g.form (S.horizonEmb (γ_loc 0))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) 0 (1 : ℝ)) = 1)
    (hγ_refl : ∀ t, |t| < ε₀ →
      S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (S.horizonEmb (γ_loc t)) =
        S.horizonEmb (γ_loc (-t)))
    {b11 : ℝ → ℝ} (hb11_cont : ContinuousAt b11 0)
    (hb11_eq : ∀ t ∈ Ioo (-ε₀) ε₀,
      S.g.form (S.horizonEmb (γ_loc t))
        ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_loc t)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_loc t)))
        ((v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_loc t)) + (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_loc t))) =
      t ^ 2 * b11 t) :
    0 < b11 0 := by
  let p₀ : S.M := S.horizonEmb (γ_loc 0)
  let e := chartAt Coord5 p₀
  let φ : ℝ → S.M → S.M := fun θ x => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) x
  let α_H : ℝ → S.M := fun t => S.horizonEmb (γ_loc t)
  have hα_H_eq : α_H = fun t => S.sliceCollar.map (0, γ_loc t) := by
    funext t; exact (S.sliceCollar_zero (γ_loc t)).symm
  have hα_H_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ α_H (Ioo (-ε₀) ε₀) := by
    rw [hα_H_eq]
    exact S.sliceCollar.embedded.isImmersion.contMDiff.comp_contMDiffOn
      (contMDiffOn_horizonCylinder (S := S) contMDiffOn_const hγ_sm)
  let F : ℝ × ℝ → S.M := fun z => φ z.1 (α_H z.2)
  have hF_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) ∞ F (Set.univ ×ˢ Ioo (-ε₀) ε₀) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × ℝ => (v.1 : ℝ) * z.1)
        (Set.univ ×ˢ Ioo (-ε₀) ε₀) :=
      (contDiff_const.mul contDiff_fst).contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × ℝ => (v.2 : ℝ) * z.1)
        (Set.univ ×ˢ Ioo (-ε₀) ε₀) :=
      (contDiff_const.mul contDiff_fst).contMDiff.contMDiffOn
    have h3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) ∞ (fun z : ℝ × ℝ => α_H z.2)
        (Set.univ ×ˢ Ioo (-ε₀) ε₀) :=
      hα_H_sm.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hz => hz.2)
    have harg := (h1.prodMk h2).prodMk h3
    exact S.axial_smooth.comp_contMDiffOn harg
  have hF_t0 : ∀ θ : ℝ, F (θ, 0) = p₀ := fun θ =>
    axialFlow_eq_self_of_vec_eq_zero S hγ_pole θ
  have htube : ∃ η : ℝ, 0 < η ∧ η < ε₀ ∧
      ∀ θ ∈ Icc (-1 : ℝ) (Real.pi + 1), ∀ t ∈ Ioo (-η) η, F (θ, t) ∈ e.source := by
    have hopen : IsOpen ((Set.univ ×ˢ Ioo (-ε₀) ε₀) ∩ F ⁻¹' e.source) :=
      hF_sm.continuousOn.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) e.open_source
    have hsub : Icc (-1 : ℝ) (Real.pi + 1) ×ˢ {(0 : ℝ)} ⊆
        (Set.univ ×ˢ Ioo (-ε₀) ε₀) ∩ F ⁻¹' e.source := by
      rintro ⟨θ, t⟩ ⟨_, ht⟩
      have ht0 : t = 0 := ht
      refine ⟨⟨trivial, by rw [ht0]; exact ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩, ?_⟩
      show F (θ, t) ∈ e.source
      rw [ht0, hF_t0 θ]; exact mem_chart_source Coord5 p₀
    obtain ⟨U, V, _, hV_open, hKU, h0V, hUV_sub⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsub
    obtain ⟨η₁, hη₁_pos, hη₁_sub⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V rfl)
    refine ⟨min (η₁ / 2) (ε₀ / 2), lt_min (half_pos hη₁_pos) (half_pos hε₀),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀), fun θ hθ t ht => ?_⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) η₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hle : min (η₁ / 2) (ε₀ / 2) ≤ η₁ / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    exact (hUV_sub ⟨hKU hθ, hη₁_sub ht_ball⟩).2
  obtain ⟨η, hη_pos, hη_lt, hF_mem⟩ := htube
  let R_F : Set (ℝ × ℝ) := Ioo (-1 : ℝ) (Real.pi + 1) ×ˢ Ioo (-η) η
  have hR_F_open : IsOpen R_F := isOpen_Ioo.prod isOpen_Ioo
  let f : ℝ × ℝ → Coord5 := fun z => e (F z)
  have hf_sm : ContDiffOn ℝ ∞ f R_F := by
    refine ContMDiffOn.contDiffOn ?_
    have hR_sub : R_F ⊆ Set.univ ×ˢ Ioo (-ε₀) ε₀ := fun z hz =>
      ⟨trivial, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    have hR_src : MapsTo F R_F e.source := fun z hz =>
      hF_mem z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2
    exact (contMDiffOn_chart (x := p₀)).comp (hF_sm.mono hR_sub) hR_src
  let W : ℝ → Coord5 := fun t => deriv (fun θ => f (θ, t)) 0
  let u : ℝ → Coord5 := fun θ => deriv (fun t => f (θ, t)) 0
  have hW_eq : ∀ t ∈ Ioo (-η) η,
      W t = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (α_H t)
        ((v.1 : ℝ) • S.Φ₁ (α_H t) + (v.2 : ℝ) • S.Φ₂ (α_H t)) := fun t ht => by
    have h0_mem : F (0, t) ∈ e.source :=
      hF_mem 0 ⟨by norm_num, by linarith [Real.pi_pos]⟩ t ht
    have hF0 : F (0, t) = α_H t := by simp [F, φ, S.axial_zero]
    rw [hF0] at h0_mem
    have hmd_e : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (α_H t) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
        (e.open_source.mem_nhds h0_mem)).mdifferentiableAt (by simp)
    have hmd_ray : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => φ θ (α_H t)) 0 := by
      have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun θ => φ θ (α_H t)) :=
        S.axial_smooth.comp ((((contDiff_const.mul contDiff_id).contMDiff).prodMk
          ((contDiff_const.mul contDiff_id).contMDiff)).prodMk contMDiff_const)
      exact hsm.contMDiffAt.mdifferentiableAt (by simp)
    have hz0t : ((0 : ℝ), t) ∈ R_F := ⟨⟨by norm_num, by linarith [Real.pi_pos]⟩, ht⟩
    have hdiff_t : DifferentiableAt ℝ (fun θ => f (θ, t)) 0 :=
      ((hf_sm.contDiffAt (hR_F_open.mem_nhds hz0t)).comp
        (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have h1 : W t = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (e ∘ fun θ => φ θ (α_H t)) 0 (1 : ℝ) := by
      rw [mfderiv_eq_fderiv_apply]
      change W t = fderiv ℝ (fun θ => f (θ, t)) 0 1
      rw [hdiff_t.hasDerivAt.hasFDerivAt.fderiv]; simp [W]
    rw [h1, mfderiv_comp_apply_model (f := e) (g := fun θ => φ θ (α_H t))
      (by simpa [φ, S.axial_zero] using hmd_e) hmd_ray 1]
    simp only [φ, mfderiv_axialFlow_ray S (v.1 : ℝ) (v.2 : ℝ) (α_H t)]
    have hpt : S.axialFlow ((v.1 : ℝ) * 0) ((v.2 : ℝ) * 0) (α_H t) = α_H t := by
      rw [mul_zero, mul_zero, S.axial_zero]
    have hcast_e : ∀ {p q : S.M} (_hpq : p = q) (u : Coord5),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e p u = mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e q u := by
      rintro p _ rfl u; rfl
    exact hcast_e hpt _
  have hW0 : W 0 = 0 := by
    rw [hW_eq 0 ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩]
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e p₀
      ((v.1 : ℝ) • S.Φ₁ p₀ + (v.2 : ℝ) • S.Φ₂ p₀) = 0
    rw [hγ_pole, map_zero]
  have hu0_ne : u 0 ≠ 0 := by
    intro hu0
    have hmd_e : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e p₀ :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Coord5 p₀))).mdifferentiableAt (by simp)
    have hmd_α : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α_H 0 :=
      (hα_H_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩)).mdifferentiableAt
        (by simp)
    have heq : (fun t => f (0, t)) = (e ∘ α_H) := by
      funext t; simp [f, F, φ, S.axial_zero]
    have hdiff_u0 : DifferentiableAt ℝ (e ∘ α_H) 0 := (hmd_e.comp (0 : ℝ) hmd_α).differentiableAt
    have h1 : u 0 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (e ∘ α_H) 0 (1 : ℝ) := by
      dsimp only [u]; rw [heq, mfderiv_eq_fderiv_apply, hdiff_u0.hasDerivAt.hasFDerivAt.fderiv]
      simp
    rw [h1, mfderiv_comp_apply_model (f := e) (g := α_H) hmd_e hmd_α 1] at hu0
    have hmd_esym : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (e p₀) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source (mem_chart_source Coord5 p₀)))).mdifferentiableAt
        (by simp)
    have hinv : (e.symm : Coord5 → S.M) ∘ e =ᶠ[𝓝 p₀] id :=
      Filter.mem_of_superset (e.open_source.mem_nhds (mem_chart_source Coord5 p₀))
        (fun x hx => e.left_inv hx)
    have hv0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α_H 0 (1 : ℝ) = 0 := by
      have hu0' : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e p₀
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α_H 0 (1 : ℝ)) = 0 := hu0
      have h2 := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (e p₀)) hu0'
      rw [ContinuousLinearMap.map_zero, ← ContinuousLinearMap.comp_apply,
        ← mfderiv_comp p₀ hmd_esym hmd_e, hinv.mfderiv_eq, mfderiv_id] at h2
      exact h2
    have hunit := hγ_unit
    change S.g.form p₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α_H 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) α_H 0 (1 : ℝ)) = 1 at hunit
    rw [hv0, map_zero] at hunit
    norm_num at hunit
  have hu_pi : u Real.pi = -u 0 := by
    have hev : (fun t => f (Real.pi, t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => f (0, -t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩] with t ht
      have htab : |t| < ε₀ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [f, F, φ, α_H, mul_zero, S.axial_zero, hγ_refl t htab]
    have hz00 : ((0 : ℝ), (0 : ℝ)) ∈ R_F :=
      ⟨⟨by norm_num, by linarith [Real.pi_pos]⟩, ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩⟩
    have hdiff0 : DifferentiableAt ℝ (fun t => f (0, t)) 0 :=
      ((hf_sm.contDiffAt (hR_F_open.mem_nhds hz00)).comp (0 : ℝ)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hneg : HasDerivAt (fun t => f (0, -t)) (-u 0) 0 := by
      have hd0 : HasDerivAt (fun t => f (0, t)) (u 0) (-0 : ℝ) := by simpa [u] using hdiff0.hasDerivAt
      have h : HasDerivAt (fun t => f (0, -t)) ((-1 : ℝ) • u 0) 0 :=
        HasDerivAt.scomp (0 : ℝ) hd0 (hasDerivAt_neg (0 : ℝ))
      rwa [neg_one_smul] at h
    rw [show u Real.pi = deriv (fun t => f (Real.pi, t)) 0 from rfl, hev.deriv_eq, hneg.deriv]
  have hW_diff0 : DifferentiableAt ℝ W 0 := by
    have hevW : W =ᶠ[𝓝 (0 : ℝ)] (fun t => (fderiv ℝ f (0, t)) (1, 0)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩] with t ht
      have hcd : ContDiffAt ℝ ∞ f (0, t) := hf_sm.contDiffAt (hR_F_open.mem_nhds
        ⟨⟨by norm_num, by linarith [Real.pi_pos]⟩, ht⟩)
      exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) t))).deriv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hevW
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) (0, 0) :=
      ((hf_sm.contDiffAt (hR_F_open.mem_nhds ⟨⟨by norm_num, by linarith [Real.pi_pos]⟩,
        ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩⟩)).fderiv_right (m := 1)
        (by simp)).differentiableAt (by simp)
    exact (hfd.comp (0 : ℝ) ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)).clm_apply
      (differentiableAt_const ((1 : ℝ), (0 : ℝ)))
  have hdW_ne : deriv W 0 ≠ 0 := by
    intro hdW0
    have hdu0 : ∀ θ ∈ Ioo (-1 : ℝ) (Real.pi + 1), deriv u θ = 0 := fun θ hθ => by
      have hθ0_mem : (θ, (0 : ℝ)) ∈ R_F := ⟨hθ, ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩⟩
      have hf_at : ContDiffAt ℝ ∞ f (θ, 0) := hf_sm.contDiffAt (hR_F_open.mem_nhds hθ0_mem)
      rw [show deriv u θ = deriv (fun s => deriv (fun t => f (s, t)) 0) θ from rfl,
        partial_mixed_eq hf_at]
      let Φ_θ : Coord5 → Coord5 := fun x => e (φ θ (e.symm x))
      have hΦ_sm : ∀ t ∈ Ioo (-η) η, ContDiffAt ℝ ∞ Φ_θ (f (0, t)) := fun t ht => by
        have h0_src : α_H t ∈ e.source := by
          have := hF_mem 0 ⟨by norm_num, by linarith [Real.pi_pos]⟩ t ht
          simpa [F, φ, S.axial_zero] using this
        have hθ_src : φ θ (α_H t) ∈ e.source := hF_mem θ (Ioo_subset_Icc_self hθ) t ht
        have hf0t : f (0, t) = e (α_H t) := by simp [f, F, φ, S.axial_zero]
        rw [hf0t]
        have h1 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ e.symm (e (α_H t)) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
            (e.open_target.mem_nhds (e.map_source h0_src))
        have h2 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (φ θ) (e.symm (e (α_H t))) :=
          (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk
            contMDiff_id)).contMDiffAt
        have h3 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ e (φ θ (e.symm (e (α_H t)))) := by
          rw [e.left_inv h0_src]
          exact (contMDiffOn_chart (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
            (e.open_source.mem_nhds hθ_src)
        exact (h3.comp (e (α_H t)) (h2.comp (e (α_H t)) h1)).contDiffAt
      have hev_ds : (fun t => deriv (fun s => f (s, t)) θ) =ᶠ[𝓝 (0 : ℝ)]
          (fun t => (fderiv ℝ Φ_θ (f (0, t))) (W t)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩] with t ht
        have hshift : (fun τ => f (θ + τ, t)) =ᶠ[𝓝 (0 : ℝ)] (fun τ => Φ_θ (f (τ, t))) := by
          filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by linarith [Real.pi_pos]⟩ :
            (0 : ℝ) ∈ Ioo (-1 : ℝ) (Real.pi + 1))] with τ hτ
          have hτ_src : F (τ, t) ∈ e.source := hF_mem τ (Ioo_subset_Icc_self hτ) t ht
          simp only [Φ_θ, f, e.left_inv hτ_src, F, φ]
          rw [← S.axial_add]
          rw [show (v.1 : ℝ) * (θ + τ) = (v.1 : ℝ) * θ + (v.1 : ℝ) * τ by ring,
            show (v.2 : ℝ) * (θ + τ) = (v.2 : ℝ) * θ + (v.2 : ℝ) * τ by ring]
        have hd_f0 : HasDerivAt (fun τ => f (τ, t)) (W t) 0 := by
          have hcd : ContDiffAt ℝ ∞ (fun τ => f (τ, t)) 0 :=
            (hf_sm.contDiffAt (hR_F_open.mem_nhds
              ⟨⟨by norm_num, by linarith [Real.pi_pos]⟩, ht⟩)).comp (0 : ℝ)
              (contDiffAt_id.prodMk contDiffAt_const)
          exact (hcd.differentiableAt (by simp)).hasDerivAt
        have hd_comp := ((hΦ_sm t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hd_f0
        have hd_shift : deriv (fun s => f (s, t)) θ = deriv (fun τ => f (θ + τ, t)) 0 := by
          have h := deriv_comp_const_add (fun s => f (s, t)) θ 0
          simpa using h.symm
        rw [hd_shift, hshift.deriv_eq]
        exact hd_comp.deriv
      rw [hev_ds.deriv_eq]
      have hA_diff : DifferentiableAt ℝ (fun t => fderiv ℝ Φ_θ (f (0, t))) 0 := by
        have h1 : DifferentiableAt ℝ (fderiv ℝ Φ_θ) (f (0, 0)) :=
          ((hΦ_sm 0 ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩).fderiv_right (m := 1)
            (by simp)).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ (fun t => f (0, t)) 0 :=
          ((hf_sm.contDiffAt (hR_F_open.mem_nhds ⟨⟨by norm_num, by linarith [Real.pi_pos]⟩,
            ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩⟩)).comp (0 : ℝ)
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        exact DifferentiableAt.comp (0 : ℝ) h1 h2
      have hd_prod := hA_diff.hasDerivAt.clm_apply hW_diff0.hasDerivAt
      rw [hd_prod.deriv, hdW0, hW0, map_zero, map_zero, add_zero]
    have hu_diff : ∀ θ ∈ Ioo (-1 : ℝ) (Real.pi + 1), DifferentiableAt ℝ u θ := fun θ hθ => by
      have hevU : u =ᶠ[𝓝 θ] (fun s => (fderiv ℝ f (s, 0)) (0, 1)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
        have hcd : ContDiffAt ℝ ∞ f (s, 0) := hf_sm.contDiffAt (hR_F_open.mem_nhds
          ⟨hs, ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩⟩)
        exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hasDerivAt_prodMk (hasDerivAt_const (0 : ℝ) s) (hasDerivAt_id (0 : ℝ)))).deriv
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hevU
      have hfd : DifferentiableAt ℝ (fderiv ℝ f) (θ, 0) :=
        ((hf_sm.contDiffAt (hR_F_open.mem_nhds
          ⟨hθ, ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩⟩)).fderiv_right (m := 1)
          (by simp)).differentiableAt (by simp)
      exact (hfd.comp θ (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))).clm_apply
        (differentiableAt_const ((0 : ℝ), (1 : ℝ)))
    have hconst : u Real.pi = u 0 :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun θ hθ => (hu_diff θ hθ).differentiableWithinAt)
        hdu0 ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by norm_num, by linarith [Real.pi_pos]⟩
    rw [hu_pi] at hconst
    have h2 : (2 : ℝ) • u 0 = 0 := by
      calc (2 : ℝ) • u 0 = u 0 + u 0 := two_smul ℝ (u 0)
        _ = 0 := eq_neg_iff_add_eq_zero.mp hconst.symm
    exact hu0_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  let v_A : TangentSpace 𝓘(ℝ, Coord5) p₀ :=
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (e p₀) (deriv W 0)
  have hvA_ne : v_A ≠ 0 := by
    intro h0
    have hmd_e : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (e.symm (e p₀)) := by
      rw [e.left_inv (mem_chart_source Coord5 p₀)]
      exact ((contMDiffOn_chart (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Coord5 p₀))).mdifferentiableAt (by simp)
    have hmd_esym : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (e p₀) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source (mem_chart_source Coord5 p₀)))).mdifferentiableAt
        (by simp)
    have hinv : (e : S.M → Coord5) ∘ e.symm =ᶠ[𝓝 (e p₀)] id :=
      Filter.mem_of_superset (e.open_target.mem_nhds (e.map_source (mem_chart_source Coord5 p₀)))
        (fun x hx => e.right_inv hx)
    have h1 := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (e.symm (e p₀)))
      (show mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (e p₀) (deriv W 0) = 0 from by
        rw [e.left_inv (mem_chart_source Coord5 p₀)]; exact h0)
    rw [map_zero, ← ContinuousLinearMap.comp_apply, ← mfderiv_comp (e p₀) hmd_e hmd_esym,
      hinv.mfderiv_eq, mfderiv_id] at h1
    exact hdW_ne h1
  let G_e_ij : Fin 5 → Fin 5 → Coord5 → ℝ := fun i j x =>
    S.g.form (e.symm x)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm x (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm x (Pi.single j 1))
  let G_e : Coord5 → Coord5 → Coord5 → ℝ := fun x w₁ w₂ =>
    ∑ i : Fin 5, ∑ j : Fin 5, G_e_ij i j x * w₁ i * w₂ j
  have hGe_apply : ∀ (x w₁ w₂ : Coord5),
      G_e x w₁ w₂ = S.g.form (e.symm x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm x w₁)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm x w₂) := by
    intro x w₁ w₂
    have hdecomp : ∀ w : Coord5, w = ∑ i : Fin 5, w i • Pi.single i (1 : ℝ) := fun w => by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hlin : ∀ w : Coord5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm x w =
          ∑ i : Fin 5, w i • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm x (Pi.single i 1) := fun w => by
      conv_lhs => rw [hdecomp w]
      exact (map_sum (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm x) _ _).trans
        (Finset.sum_congr rfl fun i _ => ContinuousLinearMap.map_smul _ _ _)
    rw [hlin w₁, hlin w₂]
    simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul,
      Finset.mul_sum, G_e, G_e_ij]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcont_ij : ∀ i j : Fin 5, ContinuousAt (G_e_ij i j) (e p₀) := by
    intro i j
    have hsm := smooth_pullback_form_on S e.open_target
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀))
      (Pi.single i 1) (Pi.single j 1)
    exact (hsm.contDiffAt (e.open_target.mem_nhds
      (e.map_source (mem_chart_source Coord5 p₀)))).continuousAt
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • W t) (𝓝[≠] 0) (𝓝 (deriv W 0)) := by
    simpa [hW0] using (hasDerivAt_iff_tendsto_slope_zero.mp hW_diff0.hasDerivAt)
  have hf0_cont : ContinuousAt (fun t : ℝ => f (0, t)) 0 :=
    ((hf_sm.contDiffAt (hR_F_open.mem_nhds
      (⟨⟨by norm_num, by linarith [Real.pi_pos]⟩, ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩⟩ :
        ((0 : ℝ), (0 : ℝ)) ∈ R_F))).comp (0 : ℝ)
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  have hf0_0 : f (0, 0) = e p₀ := by simp [f, F, φ, S.axial_zero, p₀, α_H]
  have hf0_t : Tendsto (fun t : ℝ => f (0, t)) (𝓝[≠] 0) (𝓝 (e p₀)) := by
    rw [← hf0_0]; exact hf0_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hbil_eval : ∀ {l : Filter ℝ} {u₁ u₂ : ℝ → Coord5} {u₁₀ u₂₀ : Coord5},
      Tendsto u₁ l (𝓝 u₁₀) → Tendsto u₂ l (𝓝 u₂₀) →
      Tendsto (fun t => G_e (f (0, t)) (u₁ t) (u₂ t)) (l ⊓ 𝓝[≠] 0) (𝓝 (G_e (e p₀) u₁₀ u₂₀)) := by
    intro l u₁ u₂ u₁₀ u₂₀ hu1 hu2
    dsimp only [G_e]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have h1 : Tendsto (fun t => G_e_ij i j (f (0, t))) (l ⊓ 𝓝[≠] 0) (𝓝 (G_e_ij i j (e p₀))) :=
      ((hcont_ij i j).tendsto.comp hf0_t).mono_left inf_le_right
    have h2 : Tendsto (fun t => u₁ t i) (l ⊓ 𝓝[≠] 0) (𝓝 (u₁₀ i)) :=
      ((continuous_apply i).continuousAt.tendsto.comp hu1).mono_left inf_le_left
    have h3 : Tendsto (fun t => u₂ t j) (l ⊓ 𝓝[≠] 0) (𝓝 (u₂₀ j)) :=
      ((continuous_apply j).continuousAt.tendsto.comp hu2).mono_left inf_le_left
    exact (h1.mul h2).mul h3
  have hb11_eq_g : b11 0 = S.g.form p₀ v_A v_A := by
    have hR : Tendsto (fun t : ℝ => G_e (f (0, t)) (t⁻¹ • W t) (t⁻¹ • W t))
        (𝓝[≠] 0) (𝓝 (G_e (e p₀) (deriv W 0) (deriv W 0))) := by
      simpa using hbil_eval hslope hslope
    have hL : Tendsto b11 (𝓝[≠] 0) (𝓝 (b11 0)) :=
      hb11_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        b11 t = G_e (f (0, t)) (t⁻¹ • W t) (t⁻¹ • W t) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩),
        self_mem_nhdsWithin] with t ht (ht_ne : t ≠ 0)
      have ht_eps : t ∈ Ioo (-ε₀) ε₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsrc : α_H t ∈ e.source := by
        have := hF_mem 0 ⟨by norm_num, by linarith [Real.pi_pos]⟩ t ht
        simpa [F, φ, S.axial_zero] using this
      have hf0t : f (0, t) = e (α_H t) := by simp [f, F, φ, S.axial_zero]
      have hinv_vec : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (f (0, t)) (W t) =
          (v.1 : ℝ) • S.Φ₁ (α_H t) + (v.2 : ℝ) • S.Φ₂ (α_H t) := by
        rw [hf0t, hW_eq t ht]
        have hmd_e : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (α_H t) :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
            (e.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
        have hmd_esym : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (e (α_H t)) :=
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hsrc))).mdifferentiableAt (by simp)
        have hinv : (e.symm : Coord5 → S.M) ∘ e =ᶠ[𝓝 (α_H t)] id :=
          Filter.mem_of_superset (e.open_source.mem_nhds hsrc) (fun x hx => e.left_inv hx)
        rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp (α_H t) hmd_esym hmd_e,
          hinv.mfderiv_eq, mfderiv_id]; rfl
      have hsm : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (f (0, t)) (t⁻¹ • W t) =
          t⁻¹ • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (f (0, t)) (W t) :=
        ContinuousLinearMap.map_smul _ _ _
      rw [hGe_apply, hsm, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, hinv_vec]
      have hpt : e.symm (f (0, t)) = α_H t := by rw [hf0t, e.left_inv hsrc]
      have hb := hb11_eq t ht_eps
      change S.g.form (α_H t) ((v.1 : ℝ) • S.Φ₁ (α_H t) + (v.2 : ℝ) • S.Φ₂ (α_H t))
        ((v.1 : ℝ) • S.Φ₁ (α_H t) + (v.2 : ℝ) • S.Φ₂ (α_H t)) = t ^ 2 * b11 t at hb
      rw [hpt, hb]; field_simp [ht_ne]
    have heq := tendsto_nhds_unique (hL.congr' hev) hR
    rw [heq, hGe_apply]
    have hpt : e.symm (e p₀) = p₀ := e.left_inv (mem_chart_source Coord5 p₀)
    have hcast_g : ∀ {p q : S.M} (_hpq : p = q) (u : Coord5), S.g.form p u u = S.g.form q u u := by
      rintro p _ rfl u; rfl
    exact hcast_g hpt v_A
  let N : ℝ → Coord5 := fun t =>
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (S.sliceCollar.map (0, γ_loc t))
      (S.sliceCollar.normal (0, γ_loc t))
  have hN_cont : ContinuousAt N 0 := by
    have hprod : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) ∞
        (fun t : ℝ => mkHC S 0 (γ_loc t)) 0 :=
      (contMDiffOn_horizonCylinder (S := S) contMDiffOn_const hγ_sm).contMDiffAt
        (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩)
    have hnorm_sm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Coord5)).tangent ∞
        (fun t => Bundle.TotalSpace.mk' Coord5 (S.sliceCollar.map (mkHC S 0 (γ_loc t)))
          (S.sliceCollar.normal (mkHC S 0 (γ_loc t)))) 0 :=
      S.sliceCollar.smoothNormal.contMDiffAt.comp (0 : ℝ) hprod
    have htan_e : ContMDiffAt (𝓘(ℝ, Coord5)).tangent (𝓘(ℝ, Coord5)).tangent ∞
        (tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e)
        (Bundle.TotalSpace.mk' Coord5 (S.sliceCollar.map (mkHC S 0 (γ_loc 0)))
          (S.sliceCollar.normal (mkHC S 0 (γ_loc 0)))) := by
      have hsrc0 : S.sliceCollar.map (0, γ_loc 0) ∈ e.source := by
        rw [S.sliceCollar_zero]; exact mem_chart_source Coord5 p₀
      exact ((contMDiffOn_chart (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
        (e.open_source.mem_nhds hsrc0)).contMDiffAt_tangentMap (by simp)
    have hsnd := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 𝓘(ℝ, Coord5)).contMDiffAt
      (x := tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e
        (Bundle.TotalSpace.mk' Coord5 (S.sliceCollar.map (mkHC S 0 (γ_loc 0)))
          (S.sliceCollar.normal (mkHC S 0 (γ_loc 0)))))
    exact (hsnd.comp (0 : ℝ) (htan_e.comp (0 : ℝ) hnorm_sm)).continuousAt
  have horth_vA : S.g.form p₀ (S.sliceCollar.normal (0, γ_loc 0)) v_A = 0 := by
    have hR : Tendsto (fun t : ℝ => G_e (f (0, t)) (N t) (t⁻¹ • W t))
        (𝓝[≠] 0) (𝓝 (G_e (e p₀) (N 0) (deriv W 0))) := by
      simpa using hbil_eval (hN_cont.tendsto.mono_left nhdsWithin_le_nhds) hslope
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, G_e (f (0, t)) (N t) (t⁻¹ • W t) = 0 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hη_pos, hη_pos⟩),
        self_mem_nhdsWithin] with t ht (_ht_ne : t ≠ 0)
      have hsrc : α_H t ∈ e.source := by
        have := hF_mem 0 ⟨by norm_num, by linarith [Real.pi_pos]⟩ t ht
        simpa [F, φ, S.axial_zero] using this
      have hsrc' : S.sliceCollar.map (0, γ_loc t) ∈ e.source := by
        rw [S.sliceCollar_zero]; exact hsrc
      have hf0t : f (0, t) = e (α_H t) := by simp [f, F, φ, S.axial_zero]
      have hf0t' : f (0, t) = e (S.sliceCollar.map (0, γ_loc t)) := by
        rw [S.sliceCollar_zero]; exact hf0t
      have hmd_e : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (α_H t) :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
          (e.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
      have hmd_e' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (S.sliceCollar.map (0, γ_loc t)) :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
          (e.open_source.mem_nhds hsrc')).mdifferentiableAt (by simp)
      have hmd_esym : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (e (α_H t)) :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hsrc))).mdifferentiableAt (by simp)
      have hmd_esym' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (e (S.sliceCollar.map (0, γ_loc t))) :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hsrc'))).mdifferentiableAt (by simp)
      have hinv : (e.symm : Coord5 → S.M) ∘ e =ᶠ[𝓝 (α_H t)] id :=
        Filter.mem_of_superset (e.open_source.mem_nhds hsrc) (fun x hx => e.left_inv hx)
      have hinv' : (e.symm : Coord5 → S.M) ∘ e =ᶠ[𝓝 (S.sliceCollar.map (0, γ_loc t))] id :=
        Filter.mem_of_superset (e.open_source.mem_nhds hsrc') (fun x hx => e.left_inv hx)
      have hinv_N : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (f (0, t)) (N t) =
          S.sliceCollar.normal (0, γ_loc t) := by
        rw [hf0t']; dsimp only [N]
        rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp (S.sliceCollar.map (0, γ_loc t)) hmd_esym' hmd_e',
          hinv'.mfderiv_eq, mfderiv_id]; rfl
      have hinv_W : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (f (0, t)) (W t) =
          (v.1 : ℝ) • S.Φ₁ (α_H t) + (v.2 : ℝ) • S.Φ₂ (α_H t) := by
        rw [hf0t, hW_eq t ht, ← ContinuousLinearMap.comp_apply,
          ← mfderiv_comp (α_H t) hmd_esym hmd_e, hinv.mfderiv_eq, mfderiv_id]; rfl
      have hsm : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (f (0, t)) (t⁻¹ • W t) =
          t⁻¹ • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (f (0, t)) (W t) :=
        ContinuousLinearMap.map_smul _ _ _
      rw [hGe_apply, hsm, map_smul, smul_eq_mul, hinv_N, hinv_W]
      have hpt : e.symm (f (0, t)) = α_H t := by rw [hf0t, e.left_inv hsrc]
      have ho1 := sliceCollar_normal_orth_Φ₁ S 0 (γ_loc t)
      have ho2 := sliceCollar_normal_orth_Φ₂ S 0 (γ_loc t)
      rw [S.sliceCollar_zero] at ho1 ho2
      rw [hpt]
      change t⁻¹ * S.g.form (α_H t) (S.sliceCollar.normal (0, γ_loc t))
        ((v.1 : ℝ) • S.Φ₁ (α_H t) + (v.2 : ℝ) • S.Φ₂ (α_H t)) = 0
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change t⁻¹ * ((v.1 : ℝ) * S.g.form (S.horizonEmb (γ_loc t)) _ _ +
        (v.2 : ℝ) * S.g.form (S.horizonEmb (γ_loc t)) _ _) = 0
      rw [ho1, ho2]; ring
    have heq := tendsto_nhds_unique (hR.congr' hev) tendsto_const_nhds
    have hsrc0' : S.sliceCollar.map (0, γ_loc 0) ∈ e.source := by
      rw [S.sliceCollar_zero]; exact mem_chart_source Coord5 p₀
    have hmd_e0' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (S.sliceCollar.map (0, γ_loc 0)) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
        (e.open_source.mem_nhds hsrc0')).mdifferentiableAt (by simp)
    have hmd_esym0' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (e (S.sliceCollar.map (0, γ_loc 0))) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Coord5)) (n := ∞) (x := p₀)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hsrc0'))).mdifferentiableAt (by simp)
    have hinv0' : (e.symm : Coord5 → S.M) ∘ e =ᶠ[𝓝 (S.sliceCollar.map (0, γ_loc 0))] id :=
      Filter.mem_of_superset (e.open_source.mem_nhds hsrc0') (fun x hx => e.left_inv hx)
    have hN0 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e.symm (e p₀) (N 0) =
        S.sliceCollar.normal (0, γ_loc 0) := by
      have hp0_eq : e p₀ = e (S.sliceCollar.map (0, γ_loc 0)) := by rw [S.sliceCollar_zero]
      rw [hp0_eq]; dsimp only [N]
      rw [← ContinuousLinearMap.comp_apply,
        ← mfderiv_comp (S.sliceCollar.map (0, γ_loc 0)) hmd_esym0' hmd_e0',
        hinv0'.mfderiv_eq, mfderiv_id]; rfl
    rw [hGe_apply, hN0] at heq
    have hpt : e.symm (e p₀) = p₀ := e.left_inv (mem_chart_source Coord5 p₀)
    have hcast_g : ∀ {p q : S.M} (_hpq : p = q) (u₁ u₂ : Coord5),
        S.g.form p u₁ u₂ = S.g.form q u₁ u₂ := by
      rintro p _ rfl u₁ u₂; rfl
    exact (hcast_g hpt (S.sliceCollar.normal (0, γ_loc 0)) v_A).symm.trans heq
  rw [hb11_eq_g]
  have hunit_n : S.g.form p₀ (S.sliceCollar.normal (0, γ_loc 0))
      (S.sliceCollar.normal (0, γ_loc 0)) = -1 := by
    have h := S.sliceCollar.unit (0, γ_loc 0)
    rwa [S.sliceCollar_zero] at h
  exact unit_timelike_orth_posDef S p₀ hunit_n horth_vA hvA_ne

/-! ## 4. Parametric Interval Integral Continuity & Odd-Parity Derivative Helpers -/

private lemma partialP_0_neg_v_odd {δ₁ δ₂ : ℝ}
    {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂))
    (hodd : ∀ z ∈ Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂, f (z.1, -z.2) = -f z)
    {z : Plane} (hz : z ∈ Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂) :
    partialP 0 f (z.1, -z.2) = -partialP 0 f z := by
  have hopen : IsOpen (Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂) := isOpen_Ioo.prod isOpen_Ioo
  have hz' : (z.1, -z.2) ∈ Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂ :=
    ⟨hz.1, ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩
  have hdiff1 : DifferentiableAt ℝ f (z.1, -z.2) :=
    (hf.contDiffAt (hopen.mem_nhds hz')).differentiableAt (by simp)
  have hdiff2 : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  have h1 : partialP 0 f (z.1, -z.2) = deriv (fun u => f (u, -z.2)) z.1 :=
    (hdiff1.hasFDerivAt.comp_hasDerivAt z.1
      (hasDerivAt_prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 (-z.2)))).deriv.symm
  have h2 : HasDerivAt (fun u => f (u, z.2)) (partialP 0 f z) z.1 :=
    hdiff2.hasFDerivAt.comp_hasDerivAt z.1
      (hasDerivAt_prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2))
  have hev : (fun u => f (u, -z.2)) =ᶠ[𝓝 z.1] (fun u => -f (u, z.2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz.1] with u hu
    exact hodd (u, z.2) ⟨hu, hz.2⟩
  rw [h1, hev.deriv_eq]
  exact h2.neg.deriv

private lemma continuousOn_intervalIntegral_horiz {δ : ℝ} (hδ : 0 < δ) {f : Plane → ℝ}
    (hf : ContinuousOn f (Icc 0 δ ×ˢ Icc 0 δ)) :
    ContinuousOn (fun z : Plane => ∫ r in (0 : ℝ)..z.1, f (r, z.2)) (Icc 0 δ ×ˢ Icc 0 δ) := by
  let K : Set Plane := Icc 0 δ ×ˢ Icc 0 δ
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc := hK_comp.uniformContinuousOn_of_continuous hf
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hf
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hM' : ∀ z ∈ K, ‖f z‖ ≤ M' := fun z hz => le_trans (hM z hz) (le_max_left _ _)
  rw [Metric.continuousOn_iff]
  intro z₀ hz₀ ε hε
  have hη : 0 < ε / (2 * δ) := div_pos hε (by positivity)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := huc (ε / (2 * δ)) hη
  refine ⟨min ρ₁ (ε / (2 * M')), lt_min hρ₁_pos (div_pos hε (by positivity)), fun z hz hdist => ?_⟩
  have hdist1 : dist z z₀ < ρ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist2 : dist z z₀ < ε / (2 * M') := lt_of_lt_of_le hdist (min_le_right _ _)
  have hsub_0z : uIcc 0 z.1 ⊆ Icc 0 δ := uIcc_subset_Icc ⟨le_rfl, hδ.le⟩ hz.1
  have hsub_0z0 : uIcc 0 z₀.1 ⊆ Icc 0 δ := uIcc_subset_Icc ⟨le_rfl, hδ.le⟩ hz₀.1
  have hsub_z0z : uIcc z₀.1 z.1 ⊆ Icc 0 δ := uIcc_subset_Icc hz₀.1 hz.1
  have hint_z : IntervalIntegrable (fun r => f (r, z.2)) volume 0 z.1 :=
    (hf.comp (continuousOn_id.prodMk continuousOn_const) fun r hr => ⟨hsub_0z hr, hz.2⟩).intervalIntegrable
  have hint_z0_to_z1 : IntervalIntegrable (fun r => f (r, z₀.2)) volume 0 z.1 :=
    (hf.comp (continuousOn_id.prodMk continuousOn_const) fun r hr => ⟨hsub_0z hr, hz₀.2⟩).intervalIntegrable
  have hint_z0_0 : IntervalIntegrable (fun r => f (r, z₀.2)) volume 0 z₀.1 :=
    (hf.comp (continuousOn_id.prodMk continuousOn_const) fun r hr => ⟨hsub_0z0 hr, hz₀.2⟩).intervalIntegrable
  have hint_z0_seg : IntervalIntegrable (fun r => f (r, z₀.2)) volume z₀.1 z.1 :=
    (hf.comp (continuousOn_id.prodMk continuousOn_const) fun r hr => ⟨hsub_z0z hr, hz₀.2⟩).intervalIntegrable
  have hsplit : (∫ r in (0 : ℝ)..z.1, f (r, z.2)) - (∫ r in (0 : ℝ)..z₀.1, f (r, z₀.2)) =
      (∫ r in (0 : ℝ)..z.1, (f (r, z.2) - f (r, z₀.2))) +
      (∫ r in z₀.1..z.1, f (r, z₀.2)) := by
    rw [intervalIntegral.integral_sub hint_z hint_z0_to_z1,
      ← intervalIntegral.integral_add_adjacent_intervals hint_z0_0 hint_z0_seg]
    ring
  rw [Real.dist_eq, hsplit]
  have hbd1 : ‖∫ r in (0 : ℝ)..z.1, (f (r, z.2) - f (r, z₀.2))‖ ≤ (ε / (2 * δ)) * |z.1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    rw [uIoc_of_le hz.1.1] at hr
    have hrK : (r, z.2) ∈ K := ⟨⟨hr.1.le, le_trans hr.2 hz.1.2⟩, hz.2⟩
    have hrK0 : (r, z₀.2) ∈ K := ⟨⟨hr.1.le, le_trans hr.2 hz.1.2⟩, hz₀.2⟩
    have hd_r : dist ((r, z.2) : Plane) (r, z₀.2) < ρ₁ := by
      have h1 : dist ((r, z.2) : Plane) (r, z₀.2) = dist z.2 z₀.2 := by simp [Prod.dist_eq]
      rw [h1]
      exact lt_of_le_of_lt (by rw [Prod.dist_eq] at hdist1; exact le_max_right _ _) hdist1
    exact le_of_lt (by simpa [Real.dist_eq] using hρ₁ (r, z.2) hrK (r, z₀.2) hrK0 hd_r)
  have hbd1' : |∫ r in (0 : ℝ)..z.1, (f (r, z.2) - f (r, z₀.2))| ≤ ε / 2 := by
    have h1 : |z.1 - 0| ≤ δ := by rw [sub_zero, abs_of_nonneg hz.1.1]; exact hz.1.2
    calc |∫ r in (0 : ℝ)..z.1, (f (r, z.2) - f (r, z₀.2))|
        ≤ (ε / (2 * δ)) * |z.1 - 0| := by simpa [Real.norm_eq_abs] using hbd1
      _ ≤ (ε / (2 * δ)) * δ := mul_le_mul_of_nonneg_left h1 hη.le
      _ = ε / 2 := by field_simp [hδ.ne']
  have hbd2 : |∫ r in z₀.1..z.1, f (r, z₀.2)| < ε / 2 := by
    have h1 : ‖∫ r in z₀.1..z.1, f (r, z₀.2)‖ ≤ M' * |z.1 - z₀.1| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      exact hM' _ ⟨hsub_z0z (uIoc_subset_uIcc hr), hz₀.2⟩
    have hdiff_lt : |z.1 - z₀.1| < ε / (2 * M') := by
      rw [← Real.dist_eq]
      rw [Prod.dist_eq] at hdist2
      exact lt_of_le_of_lt (le_max_left _ _) hdist2
    calc |∫ r in z₀.1..z.1, f (r, z₀.2)|
        ≤ M' * |z.1 - z₀.1| := by simpa [Real.norm_eq_abs] using h1
      _ < M' * (ε / (2 * M')) := mul_lt_mul_of_pos_left hdiff_lt hM'_pos
      _ = ε / 2 := by field_simp [hM'_pos.ne']
  calc |(∫ r in (0 : ℝ)..z.1, (f (r, z.2) - f (r, z₀.2))) + ∫ r in z₀.1..z.1, f (r, z₀.2)|
      ≤ |∫ r in (0 : ℝ)..z.1, (f (r, z.2) - f (r, z₀.2))| + |∫ r in z₀.1..z.1, f (r, z₀.2)| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hbd1' hbd2
    _ = ε := by ring

private lemma tendsto_intervalIntegral_diag_vert {δ v : ℝ} (hδ : 0 < δ) (hv0 : 0 < v)
    (hv : v ≤ δ) {f : Plane → ℝ} (hf : ContinuousOn f (Icc 0 δ ×ˢ Icc 0 δ)) :
    Tendsto (fun ε : ℝ => ∫ s in ε..v, f (ε, s)) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..v, f (0, s))) := by
  let K : Set Plane := Icc 0 δ ×ˢ Icc 0 δ
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc := hK_comp.uniformContinuousOn_of_continuous hf
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hf
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hM' : ∀ z ∈ K, ‖f z‖ ≤ M' := fun z hz => le_trans (hM z hz) (le_max_left _ _)
  rw [Metric.tendsto_nhds]
  intro η hη
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := huc (η / (2 * δ)) (div_pos hη (by positivity))
  have hmem : Ioo (0 : ℝ) (min (min v ρ₁) (η / (2 * M'))) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (lt_min hv0 hρ₁_pos) (div_pos hη (by positivity)))
  filter_upwards [hmem] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt_v : ε < v := lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_lt_ρ : ε < ρ₁ := lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_lt_M : ε < η / (2 * M') := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hε_le_δ : ε ≤ δ := le_trans hε_lt_v.le hv
  have hint_ε : IntervalIntegrable (fun s => f (ε, s)) volume ε v :=
    (hf.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => by
      rw [uIcc_of_le hε_lt_v.le] at hs
      exact ⟨⟨hε_pos.le, hε_le_δ⟩, ⟨le_trans hε_pos.le hs.1, le_trans hs.2 hv⟩⟩).intervalIntegrable
  have hint_0_εv : IntervalIntegrable (fun s => f (0, s)) volume ε v :=
    (hf.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => by
      rw [uIcc_of_le hε_lt_v.le] at hs
      exact ⟨⟨le_rfl, hδ.le⟩, ⟨le_trans hε_pos.le hs.1, le_trans hs.2 hv⟩⟩).intervalIntegrable
  have hint_0_0ε : IntervalIntegrable (fun s => f (0, s)) volume 0 ε :=
    (hf.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => by
      rw [uIcc_of_le hε_pos.le] at hs
      exact ⟨⟨le_rfl, hδ.le⟩, ⟨hs.1, le_trans hs.2 hε_le_δ⟩⟩).intervalIntegrable
  have hsplit : (∫ s in ε..v, f (ε, s)) - (∫ s in (0 : ℝ)..v, f (0, s)) =
      (∫ s in ε..v, (f (ε, s) - f (0, s))) - (∫ s in (0 : ℝ)..ε, f (0, s)) := by
    rw [intervalIntegral.integral_sub hint_ε hint_0_εv,
      ← intervalIntegral.integral_add_adjacent_intervals hint_0_0ε hint_0_εv]
    ring
  rw [Real.dist_eq, hsplit]
  have hbd1 : |∫ s in ε..v, (f (ε, s) - f (0, s))| ≤ η / 2 := by
    have h1 : ‖∫ s in ε..v, (f (ε, s) - f (0, s))‖ ≤ (η / (2 * δ)) * |v - ε| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le hε_lt_v.le] at hs
      have hsK : (ε, s) ∈ K := ⟨⟨hε_pos.le, hε_le_δ⟩, ⟨le_trans hε_pos.le hs.1.le, le_trans hs.2 hv⟩⟩
      have hsK0 : (0, s) ∈ K := ⟨⟨le_rfl, hδ.le⟩, ⟨le_trans hε_pos.le hs.1.le, le_trans hs.2 hv⟩⟩
      have hd : dist ((ε, s) : Plane) (0, s) < ρ₁ := by
        simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos hε_pos, max_eq_left hε_pos.le] using hε_lt_ρ
      exact le_of_lt (by simpa [Real.dist_eq] using hρ₁ (ε, s) hsK (0, s) hsK0 hd)
    have hve : |v - ε| ≤ δ := by rw [abs_of_pos (sub_pos.mpr hε_lt_v)]; linarith
    calc |∫ s in ε..v, (f (ε, s) - f (0, s))|
        ≤ (η / (2 * δ)) * |v - ε| := by simpa [Real.norm_eq_abs] using h1
      _ ≤ (η / (2 * δ)) * δ := mul_le_mul_of_nonneg_left hve (by positivity)
      _ = η / 2 := by field_simp [hδ.ne']
  have hbd2 : |∫ s in (0 : ℝ)..ε, f (0, s)| < η / 2 := by
    have h1 : ‖∫ s in (0 : ℝ)..ε, f (0, s)‖ ≤ M' * |ε - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le hε_pos.le] at hs
      exact hM' (0, s) ⟨⟨le_rfl, hδ.le⟩, ⟨hs.1.le, le_trans hs.2 hε_le_δ⟩⟩
    calc |∫ s in (0 : ℝ)..ε, f (0, s)|
        ≤ M' * ε := by simpa [Real.norm_eq_abs, abs_of_pos hε_pos] using h1
      _ < M' * (η / (2 * M')) := mul_lt_mul_of_pos_left hε_lt_M hM'_pos
      _ = η / 2 := by field_simp [hM'_pos.ne']
  calc |(∫ s in ε..v, (f (ε, s) - f (0, s))) - ∫ s in (0 : ℝ)..ε, f (0, s)|
      ≤ |∫ s in ε..v, (f (ε, s) - f (0, s))| + |∫ s in (0 : ℝ)..ε, f (0, s)| := abs_sub _ _
    _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt hbd1 hbd2
    _ = η := by ring

/-! ## 5. Unified Horizon-Pole `CornerSliceModel` in Resolved `(u, v) = (√ρ, t)` Coordinates -/

private def horizonBasisMat (S : SmoothVacuumBlackHoleExterior) (v w : ℤ × ℤ) : Mat :=
  !![1, 0, 0;
     S.Ω₁, (v.1 : ℝ), (w.1 : ℝ);
     S.Ω₂, (v.2 : ℝ), (w.2 : ℝ)]

private lemma horizonBasisMat_det (S : SmoothVacuumBlackHoleExterior) {v w : ℤ × ℤ}
    (hdet : v.1 * w.2 - v.2 * w.1 = 1) :
    (horizonBasisMat S v w).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [horizonBasisMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hR : (v.1 : ℝ) * (w.2 : ℝ) - (v.2 : ℝ) * (w.1 : ℝ) = 1 := by exact_mod_cast hdet
  linarith

private def poleSchurSub (a00 a01 a02 a11 a12 a22 cr0 hr1 cr2 ht0 ht1 ht2 u v : ℝ) : BaseMat :=
  let D := scaledCornerInnerDet a00 a01 a02 a11 a12 a22 u v
  let c00 := a11 * a22 - v ^ 2 * a12 ^ 2
  let c01 := a02 * a12 - a01 * a22
  let c02 := v ^ 2 * a01 * a12 - a11 * a02
  let c11 := a00 * a22 - u ^ 2 * a02 ^ 2
  let c12 := u ^ 2 * a01 * a02 - a00 * a12
  let c22 := a00 * a11 - u ^ 2 * v ^ 2 * a01 ^ 2
  let s00 := 4 * cr0 ^ 2 * c00 + 4 * u ^ 2 * v ^ 2 * hr1 ^ 2 * c11 + 4 * u ^ 2 * cr2 ^ 2 * c22 +
    8 * u ^ 2 * v ^ 2 * cr0 * hr1 * c01 + 8 * u ^ 2 * cr0 * cr2 * c02 +
    8 * u ^ 2 * v ^ 2 * hr1 * cr2 * c12
  let s01 := u * v * (2 * cr0 * ht0 * c00 + 2 * u ^ 2 * hr1 * ht1 * c11 +
    2 * u ^ 2 * cr2 * ht2 * c22 +
    (2 * u ^ 2 * cr0 * ht1 + 2 * u ^ 2 * v ^ 2 * hr1 * ht0) * c01 +
    (2 * u ^ 2 * cr0 * ht2 + 2 * u ^ 2 * cr2 * ht0) * c02 +
    (2 * u ^ 2 * v ^ 2 * hr1 * ht2 + 2 * u ^ 2 * cr2 * ht1) * c12)
  let s11 := u ^ 2 * v ^ 2 * ht0 ^ 2 * c00 + u ^ 4 * ht1 ^ 2 * c11 +
    u ^ 4 * v ^ 2 * ht2 ^ 2 * c22 + 2 * u ^ 4 * v ^ 2 * ht0 * ht1 * c01 +
    2 * u ^ 4 * v ^ 2 * ht0 * ht2 * c02 + 2 * u ^ 4 * v ^ 2 * ht1 * ht2 * c12
  D⁻¹ • !![s00, s01; s01, s11]

private lemma poleSchurSub_eq_matrix_prod
    (a00 a01 a02 a11 a12 a22 cr0 hr1 cr2 ht0 ht1 ht2 u v : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hD : scaledCornerInnerDet a00 a01 a02 a11 a12 a22 u v ≠ 0) :
    let M := scaledCornerMat a00 a01 a02 a11 a12 a22 u v
    let C : Matrix (Fin 3) (Fin 2) ℝ :=
      !![2 * u * cr0, u ^ 2 * v * ht0;
         2 * u * v ^ 2 * hr1, u ^ 2 * v * ht1;
         2 * u * cr2, u ^ 2 * v * ht2]
    Cᵀ * M⁻¹ * C = poleSchurSub a00 a01 a02 a11 a12 a22 cr0 hr1 cr2 ht0 ht1 ht2 u v := by
  intro M C
  set D := scaledCornerInnerDet a00 a01 a02 a11 a12 a22 u v
  set Cadj := scaledCornerCAdj a00 a01 a02 a11 a12 a22 u v
  have hM_det : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, scaledCornerMat_det]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv)) hD
  have hinv_eq : M⁻¹ = D⁻¹ • (Matrix.diagonal ![(u ^ 2)⁻¹, (v ^ 2)⁻¹, 1] * Cadj) := by
    have hprod : (D⁻¹ • (Matrix.diagonal ![(u ^ 2)⁻¹, (v ^ 2)⁻¹, 1] * Cadj)) * M = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, scaledCornerCAdj_mul_mat, Matrix.mul_smul,
        smul_smul, inv_mul_cancel₀ hD, one_smul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.diagonal,
          inv_mul_cancel₀ (pow_ne_zero 2 hu), inv_mul_cancel₀ (pow_ne_zero 2 hv)]
    have h1 := congrArg (· * M⁻¹) hprod
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_det, Matrix.mul_one, Matrix.one_mul] at h1
    exact h1.symm
  rw [hinv_eq, Matrix.mul_smul, Matrix.smul_mul]
  dsimp only [poleSchurSub]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [C, Cadj, scaledCornerCAdj, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three, ite_true, ite_false,
      Fin.isValue, Fin.reduceEq, zero_mul, add_zero, zero_add] <;>
    (field_simp [hu, hv]; ring)

private lemma scaledCornerInnerDet_contDiffOn {V : Set Plane}
    {a00 a01 a02 a11 a12 a22 : Plane → ℝ}
    (ha00 : ContDiffOn ℝ ∞ a00 V) (ha01 : ContDiffOn ℝ ∞ a01 V)
    (ha02 : ContDiffOn ℝ ∞ a02 V) (ha11 : ContDiffOn ℝ ∞ a11 V)
    (ha12 : ContDiffOn ℝ ∞ a12 V) (ha22 : ContDiffOn ℝ ∞ a22 V) :
    ContDiffOn ℝ ∞ (fun z =>
      scaledCornerInnerDet (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2) V := by
  unfold scaledCornerInnerDet
  have h1 := contDiffOn_fst (𝕜 := ℝ) (n := ∞) (s := V)
  have h2 := contDiffOn_snd (𝕜 := ℝ) (n := ∞) (s := V)
  exact ((((ha00.mul ha11).mul ha22).sub
    (((h2.pow 2).mul ha00).mul (ha12.pow 2))).sub
    (((h1.pow 2).mul ha11).mul (ha02.pow 2))).add
    (((((contDiffOn_const.mul (h1.pow 2)).mul (h2.pow 2)).mul ha01).mul ha02).mul ha12)
    |>.sub ((((h1.pow 2).mul (h2.pow 2)).mul (ha01.pow 2)).mul ha22)

private lemma poleSchurSub_contDiffOn {V : Set Plane}
    {a00 a01 a02 a11 a12 a22 cr0 hr1 cr2 ht0 ht1 ht2 : Plane → ℝ}
    (ha00 : ContDiffOn ℝ ∞ a00 V) (ha01 : ContDiffOn ℝ ∞ a01 V)
    (ha02 : ContDiffOn ℝ ∞ a02 V) (ha11 : ContDiffOn ℝ ∞ a11 V)
    (ha12 : ContDiffOn ℝ ∞ a12 V) (ha22 : ContDiffOn ℝ ∞ a22 V)
    (hcr0 : ContDiffOn ℝ ∞ cr0 V) (hhr1 : ContDiffOn ℝ ∞ hr1 V) (hcr2 : ContDiffOn ℝ ∞ cr2 V)
    (hht0 : ContDiffOn ℝ ∞ ht0 V) (hht1 : ContDiffOn ℝ ∞ ht1 V) (hht2 : ContDiffOn ℝ ∞ ht2 V)
    (hDne : ∀ z ∈ V,
      scaledCornerInnerDet (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2 ≠ 0) :
    ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z =>
      poleSchurSub (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z)
        (cr0 z) (hr1 z) (cr2 z) (ht0 z) (ht1 z) (ht2 z) z.1 z.2 i j) V := by
  intro i j
  have hDinv : ContDiffOn ℝ ∞ (fun z =>
      (scaledCornerInnerDet (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2)⁻¹) V :=
    (scaledCornerInnerDet_contDiffOn ha00 ha01 ha02 ha11 ha12 ha22).inv hDne
  have h1 := contDiffOn_fst (𝕜 := ℝ) (n := ∞) (s := V)
  have h2 := contDiffOn_snd (𝕜 := ℝ) (n := ∞) (s := V)
  have hc00 : ContDiffOn ℝ ∞ (fun z => a11 z * a22 z - z.2 ^ 2 * a12 z ^ 2) V :=
    (ha11.mul ha22).sub ((h2.pow 2).mul (ha12.pow 2))
  have hc01 : ContDiffOn ℝ ∞ (fun z => a02 z * a12 z - a01 z * a22 z) V :=
    (ha02.mul ha12).sub (ha01.mul ha22)
  have hc02 : ContDiffOn ℝ ∞ (fun z => z.2 ^ 2 * a01 z * a12 z - a11 z * a02 z) V :=
    (((h2.pow 2).mul ha01).mul ha12).sub (ha11.mul ha02)
  have hc11 : ContDiffOn ℝ ∞ (fun z => a00 z * a22 z - z.1 ^ 2 * a02 z ^ 2) V :=
    (ha00.mul ha22).sub ((h1.pow 2).mul (ha02.pow 2))
  have hc12 : ContDiffOn ℝ ∞ (fun z => z.1 ^ 2 * a01 z * a02 z - a00 z * a12 z) V :=
    (((h1.pow 2).mul ha01).mul ha02).sub (ha00.mul ha12)
  have hc22 : ContDiffOn ℝ ∞ (fun z => a00 z * a11 z - z.1 ^ 2 * z.2 ^ 2 * a01 z ^ 2) V :=
    (ha00.mul ha11).sub (((h1.pow 2).mul (h2.pow 2)).mul (ha01.pow 2))
  have hs00 : ContDiffOn ℝ ∞ (fun z =>
      4 * cr0 z ^ 2 * (a11 z * a22 z - z.2 ^ 2 * a12 z ^ 2) +
      4 * z.1 ^ 2 * z.2 ^ 2 * hr1 z ^ 2 * (a00 z * a22 z - z.1 ^ 2 * a02 z ^ 2) +
      4 * z.1 ^ 2 * cr2 z ^ 2 * (a00 z * a11 z - z.1 ^ 2 * z.2 ^ 2 * a01 z ^ 2) +
      8 * z.1 ^ 2 * z.2 ^ 2 * cr0 z * hr1 z * (a02 z * a12 z - a01 z * a22 z) +
      8 * z.1 ^ 2 * cr0 z * cr2 z * (z.2 ^ 2 * a01 z * a12 z - a11 z * a02 z) +
      8 * z.1 ^ 2 * z.2 ^ 2 * hr1 z * cr2 z * (z.1 ^ 2 * a01 z * a02 z - a00 z * a12 z)) V := by
    have ha := ((contDiffOn_const (c := (4 : ℝ))).mul (hcr0.pow 2)).mul hc00
    have hb := ((((contDiffOn_const (c := (4 : ℝ))).mul (h1.pow 2)).mul (h2.pow 2)).mul (hhr1.pow 2)).mul hc11
    have hc := (((contDiffOn_const (c := (4 : ℝ))).mul (h1.pow 2)).mul (hcr2.pow 2)).mul hc22
    have hd := (((((contDiffOn_const (c := (8 : ℝ))).mul (h1.pow 2)).mul (h2.pow 2)).mul hcr0).mul hhr1).mul hc01
    have he := ((((contDiffOn_const (c := (8 : ℝ))).mul (h1.pow 2)).mul hcr0).mul hcr2).mul hc02
    have hf := (((((contDiffOn_const (c := (8 : ℝ))).mul (h1.pow 2)).mul (h2.pow 2)).mul hhr1).mul hcr2).mul hc12
    exact ((((ha.add hb).add hc).add hd).add he).add hf
  have hs01 : ContDiffOn ℝ ∞ (fun z =>
      z.1 * z.2 *
        (2 * cr0 z * ht0 z * (a11 z * a22 z - z.2 ^ 2 * a12 z ^ 2) +
          2 * z.1 ^ 2 * hr1 z * ht1 z * (a00 z * a22 z - z.1 ^ 2 * a02 z ^ 2) +
          2 * z.1 ^ 2 * cr2 z * ht2 z * (a00 z * a11 z - z.1 ^ 2 * z.2 ^ 2 * a01 z ^ 2) +
          (2 * z.1 ^ 2 * cr0 z * ht1 z + 2 * z.1 ^ 2 * z.2 ^ 2 * hr1 z * ht0 z) *
            (a02 z * a12 z - a01 z * a22 z) +
          (2 * z.1 ^ 2 * cr0 z * ht2 z + 2 * z.1 ^ 2 * cr2 z * ht0 z) *
            (z.2 ^ 2 * a01 z * a12 z - a11 z * a02 z) +
          (2 * z.1 ^ 2 * z.2 ^ 2 * hr1 z * ht2 z + 2 * z.1 ^ 2 * cr2 z * ht1 z) *
            (z.1 ^ 2 * a01 z * a02 z - a00 z * a12 z))) V := by
    have htA := (((contDiffOn_const (c := (2 : ℝ))).mul hcr0).mul hht0).mul hc00
    have htB := ((((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 2)).mul hhr1).mul hht1).mul hc11
    have htC := ((((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 2)).mul hcr2).mul hht2).mul hc22
    have htD := (((((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 2)).mul hcr0).mul hht1).add
      (((((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 2)).mul (h2.pow 2)).mul hhr1).mul hht0)).mul hc01
    have htE := (((((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 2)).mul hcr0).mul hht2).add
      ((((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 2)).mul hcr2).mul hht0)).mul hc02
    have htF := ((((((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 2)).mul (h2.pow 2)).mul hhr1).mul hht2).add
      ((((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 2)).mul hcr2).mul hht1)).mul hc12
    exact (h1.mul h2).mul (((((htA.add htB).add htC).add htD).add htE).add htF)
  have hs11 : ContDiffOn ℝ ∞ (fun z =>
      z.1 ^ 2 * z.2 ^ 2 * ht0 z ^ 2 * (a11 z * a22 z - z.2 ^ 2 * a12 z ^ 2) +
      z.1 ^ 4 * ht1 z ^ 2 * (a00 z * a22 z - z.1 ^ 2 * a02 z ^ 2) +
      z.1 ^ 4 * z.2 ^ 2 * ht2 z ^ 2 * (a00 z * a11 z - z.1 ^ 2 * z.2 ^ 2 * a01 z ^ 2) +
      2 * z.1 ^ 4 * z.2 ^ 2 * ht0 z * ht1 z * (a02 z * a12 z - a01 z * a22 z) +
      2 * z.1 ^ 4 * z.2 ^ 2 * ht0 z * ht2 z * (z.2 ^ 2 * a01 z * a12 z - a11 z * a02 z) +
      2 * z.1 ^ 4 * z.2 ^ 2 * ht1 z * ht2 z * (z.1 ^ 2 * a01 z * a02 z - a00 z * a12 z)) V := by
    have ha := (((h1.pow 2).mul (h2.pow 2)).mul (hht0.pow 2)).mul hc00
    have hb := ((h1.pow 4).mul (hht1.pow 2)).mul hc11
    have hc := (((h1.pow 4).mul (h2.pow 2)).mul (hht2.pow 2)).mul hc22
    have hd := (((((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 4)).mul (h2.pow 2)).mul hht0).mul hht1).mul hc01
    have he := (((((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 4)).mul (h2.pow 2)).mul hht0).mul hht2).mul hc02
    have hf := (((((contDiffOn_const (c := (2 : ℝ))).mul (h1.pow 4)).mul (h2.pow 2)).mul hht1).mul hht2).mul hc12
    exact ((((ha.add hb).add hc).add hd).add he).add hf
  match i, j with
  | 0, 0 => exact hDinv.mul hs00
  | 0, 1 => exact hDinv.mul hs01
  | 1, 0 => exact hDinv.mul hs01
  | 1, 1 => exact hDinv.mul hs11

private def emb25CLM : Plane →L[ℝ] Coord5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun (z : Plane) => (![0, 0, 0, z.1, z.2] : Coord5)
      map_add' := fun a b => by ext k; fin_cases k <;> simp
      map_smul' := fun c a => by ext k; fin_cases k <;> simp }

private def refl5CLM : Coord5 →L[ℝ] Coord5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun (x : Coord5) => (![x 0, x 1, x 2, x 3, -x 4] : Coord5)
      map_add' := fun a b => by ext k; fin_cases k <;> simp [add_comm]
      map_smul' := fun c a => by ext k; fin_cases k <;> simp }

/-- Pullback of `S.g` along the equivariant 5D extension `(s, θ₁, θ₂, ρ, t) ↦ stationFlow s
(axialFlow θ₁ θ₂ (ψ (ρ, t)))`: gives `C^∞` smoothness and exact `t ↦ -t` parity for all base
metric and symmetry-base coupling entries of `ψ` on `R₀`. -/
private lemma poleCollar_F5_smooth_and_parity (S : SmoothVacuumBlackHoleExterior)
    {ψ : Plane → S.M} {v : ℤ × ℤ} {ε₀ : ℝ}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ ψ (Ioo (-ε₀) ε₀ ×ˢ Ioo (-ε₀) ε₀))
    (hψ_refl : ∀ z ∈ Ioo (-ε₀) ε₀ ×ˢ Ioo (-ε₀) ε₀,
      S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (ψ z) = ψ (z.1, -z.2)) :
    let R₀ : Set Plane := Ioo (-ε₀) ε₀ ×ˢ Ioo (-ε₀) ε₀
    let frame : ∀ z : Plane, Fin 5 → TangentSpace 𝓘(ℝ, Coord5) (ψ z) := fun z =>
      ![S.T (ψ z), S.Φ₁ (ψ z), S.Φ₂ (ψ z),
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ z (1, 0),
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ z (0, 1)]
    (∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun z => S.g.form (ψ z) (frame z i) (frame z j)) R₀) ∧
    (∀ z ∈ R₀, ∀ i j : Fin 5,
      S.g.form (ψ (z.1, -z.2)) (frame (z.1, -z.2) i) (frame (z.1, -z.2) j) =
        (if i = 4 then (-1 : ℝ) else 1) * (if j = 4 then (-1 : ℝ) else 1) *
          S.g.form (ψ z) (frame z i) (frame z j)) := by
  intro R₀ frame
  have hR₀_open : IsOpen R₀ := isOpen_Ioo.prod isOpen_Ioo
  let U5 : Set Coord5 := {x : Coord5 | (x 3, x 4) ∈ R₀}
  have hU5_open : IsOpen U5 :=
    hR₀_open.preimage ((continuous_apply 3).prodMk (continuous_apply 4))
  let F5 : Coord5 → S.M := fun x =>
    S.stationFlow (x 0) (S.axialFlow (x 1) (x 2) (ψ (x 3, x 4)))
  have hF5_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ F5 U5 := by
    have h0 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 0) U5 :=
      (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5)).contMDiff.contMDiffOn
    have h1 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 1) U5 :=
      (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (1 : Fin 5)).contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 2) U5 :=
      (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (2 : Fin 5)).contMDiff.contMDiffOn
    have h34 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ (fun x : Coord5 => (x 3, x 4)) U5 :=
      ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (3 : Fin 5)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (4 : Fin 5))).contMDiff.contMDiffOn
    have hψ5 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (fun x : Coord5 => ψ (x 3, x 4)) U5 :=
      hψ_sm.comp h34 (fun _ hx => hx)
    have hax : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞
        (fun x : Coord5 => S.axialFlow (x 1) (x 2) (ψ (x 3, x 4))) U5 :=
      S.axial_smooth.comp_contMDiffOn ((h1.prodMk h2).prodMk hψ5)
    exact S.station_smooth.comp_contMDiffOn (h0.prodMk hax)
  have hF5_emb : ∀ z : Plane, F5 (emb25CLM z) = ψ z := fun z => by
    simp [F5, emb25CLM, S.station_zero, S.axial_zero]
  have hcast_pt : ∀ {a b : Coord5} (hab : a = b) (v₅ : Coord5),
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 a v₅ =
        (congrArg F5 hab).symm ▸ mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 b v₅ := by
    rintro a _ rfl v₅; rfl
  have hF5_deriv : ∀ z ∈ R₀, ∀ k : Fin 5,
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single k 1) : Coord5) = frame z k := by
    intro z hz k
    have hz5 : emb25CLM z ∈ U5 := by simpa [U5, emb25CLM] using hz
    have hmd_F5 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) :=
      (hF5_sm.contMDiffAt (hU5_open.mem_nhds hz5)).mdifferentiableAt (by simp)
    have hline : ∀ v₅ : Coord5,
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) v₅ : Coord5) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun t : ℝ => F5 (emb25CLM z + t • v₅)) 0 (1 : ℝ) := by
      intro v₅
      let γ : ℝ → Coord5 := fun t => emb25CLM z + t • v₅
      have hγ0 : γ 0 = emb25CLM z := by simp [γ]
      have hγ_hd : HasDerivAt γ v₅ 0 := by
        simpa [γ] using HasDerivAt.const_add (emb25CLM z) ((hasDerivAt_id (0 : ℝ)).smul_const v₅)
      have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 := hγ_hd.differentiableAt.mdifferentiableAt
      have hdγ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) = v₅ := by
        rw [mfderiv_eq_fderiv_apply, hγ_hd.hasFDerivAt.fderiv]; simp; rfl
      have hcomp := mfderiv_comp_apply_model (f := F5) (g := γ)
        (by rwa [hγ0] : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (γ 0)) hγ_md 1
      rw [hdγ] at hcomp
      have hcast_c : ∀ {a b : Coord5} (_hab : a = b) (w : Coord5),
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 a w : Coord5) =
            mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 b w := by
        rintro a _ rfl w; rfl
      exact (hcast_c hγ0.symm v₅).trans hcomp.symm
    have hsub : ∀ (g₁ g₂ : ℝ → S.M) (_h : g₁ = g₂),
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g₁ 0 (1 : ℝ) : Coord5) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g₂ 0 (1 : ℝ) := by
      rintro g₁ _ rfl; rfl
    have hcoord : ∀ (k' m : Fin 5) (t : ℝ),
        (emb25CLM z + t • (Pi.single k' (1 : ℝ) : Coord5)) m =
          (![0, 0, 0, z.1, z.2] : Coord5) m + if m = k' then t else 0 := fun k' m t => by
      simp [emb25CLM, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [hline (Pi.single k 1)]
    match k with
    | 0 =>
      have hfun : (fun t : ℝ => F5 (emb25CLM z + t • (Pi.single (0 : Fin 5) (1 : ℝ) : Coord5))) =
          fun t => S.stationFlow t (ψ z) := by
        funext t; simp only [F5, hcoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceEq, ite_true, ite_false, zero_add, add_zero, S.axial_zero]
      exact (hsub _ _ hfun).trans (S.T_gen (ψ z)).symm
    | 1 =>
      have hfun : (fun t : ℝ => F5 (emb25CLM z + t • (Pi.single (1 : Fin 5) (1 : ℝ) : Coord5))) =
          fun t => S.axialFlow t 0 (ψ z) := by
        funext t; simp only [F5, hcoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceEq, ite_true, ite_false, zero_add, add_zero, S.station_zero]
      exact (hsub _ _ hfun).trans (S.Φ₁_gen (ψ z)).symm
    | 2 =>
      have hfun : (fun t : ℝ => F5 (emb25CLM z + t • (Pi.single (2 : Fin 5) (1 : ℝ) : Coord5))) =
          fun t => S.axialFlow 0 t (ψ z) := by
        funext t; simp only [F5, hcoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceEq, ite_true, ite_false, zero_add, add_zero, S.station_zero]
      exact (hsub _ _ hfun).trans (S.Φ₂_gen (ψ z)).symm
    | 3 =>
      have hfun : (fun t : ℝ => F5 (emb25CLM z + t • (Pi.single (3 : Fin 5) (1 : ℝ) : Coord5))) =
          ψ ∘ fun t : ℝ => (z.1 + t, z.2) := by
        funext t; simp only [F5, Function.comp_apply, hcoord, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ite_true, ite_false,
          add_zero, S.station_zero, S.axial_zero]
      rw [hsub _ _ hfun]
      have hmd_ψ : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ (z.1 + 0, z.2) := by
        simpa using (hψ_sm.contMDiffAt (hR₀_open.mem_nhds hz)).mdifferentiableAt (by simp)
      have hγ_hd : HasDerivAt (fun t : ℝ => ((z.1 + t, z.2) : Plane)) (1, 0) 0 :=
        hasDerivAt_prodMk ((hasDerivAt_id (0 : ℝ)).const_add z.1) (hasDerivAt_const (0 : ℝ) z.2)
      have hdγ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (fun t : ℝ => ((z.1 + t, z.2) : Plane)) 0 (1 : ℝ) = (1, 0) := by
        rw [mfderiv_eq_fderiv_apply, hγ_hd.hasFDerivAt.fderiv]; simp; rfl
      rw [mfderiv_comp_apply_model (f := ψ) (g := fun t : ℝ => ((z.1 + t, z.2) : Plane))
        hmd_ψ hγ_hd.differentiableAt.mdifferentiableAt 1, hdγ]
      have hcast_ψ : ∀ {a b : Plane} (_hab : a = b) (v : Plane),
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ a v : Coord5) =
            mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ b v := by
        rintro a _ rfl v; rfl
      exact hcast_ψ (show ((z.1 + 0, z.2) : Plane) = z by simp) (1, 0)
    | 4 =>
      have hfun : (fun t : ℝ => F5 (emb25CLM z + t • (Pi.single (4 : Fin 5) (1 : ℝ) : Coord5))) =
          ψ ∘ fun t : ℝ => (z.1, z.2 + t) := by
        funext t; simp only [F5, Function.comp_apply, hcoord, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ite_true, ite_false,
          add_zero, S.station_zero, S.axial_zero]
      rw [hsub _ _ hfun]
      have hmd_ψ : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ (z.1, z.2 + 0) := by
        simpa using (hψ_sm.contMDiffAt (hR₀_open.mem_nhds hz)).mdifferentiableAt (by simp)
      have hγ_hd : HasDerivAt (fun t : ℝ => ((z.1, z.2 + t) : Plane)) (0, 1) 0 :=
        hasDerivAt_prodMk (hasDerivAt_const (0 : ℝ) z.1) ((hasDerivAt_id (0 : ℝ)).const_add z.2)
      have hdγ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (fun t : ℝ => ((z.1, z.2 + t) : Plane)) 0 (1 : ℝ) = (0, 1) := by
        rw [mfderiv_eq_fderiv_apply, hγ_hd.hasFDerivAt.fderiv]; simp; rfl
      rw [mfderiv_comp_apply_model (f := ψ) (g := fun t : ℝ => ((z.1, z.2 + t) : Plane))
        hmd_ψ hγ_hd.differentiableAt.mdifferentiableAt 1, hdγ]
      have hcast_ψ : ∀ {a b : Plane} (_hab : a = b) (v : Plane),
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ a v : Coord5) =
            mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ b v := by
        rintro a _ rfl v; rfl
      exact hcast_ψ (show ((z.1, z.2 + 0) : Plane) = z by simp) (0, 1)
  have hcast_form : ∀ {p q : S.M} (hpq : p = q) (u₁ u₂ : TangentSpace 𝓘(ℝ, Coord5) q),
      S.g.form p (hpq.symm ▸ u₁) (hpq.symm ▸ u₂) = S.g.form q u₁ u₂ := by
    rintro p _ rfl u₁ u₂; rfl
  have hcast_form_c : ∀ {p q : S.M} (_hpq : p = q) (u₁ u₂ : Coord5),
      S.g.form p u₁ u₂ = S.g.form q u₁ u₂ := by
    rintro p _ rfl u₁ u₂; rfl
  have hform_eq : ∀ z ∈ R₀, ∀ i j : Fin 5,
      S.g.form (F5 (emb25CLM z))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single j 1)) =
      S.g.form (ψ z) (frame z i) (frame z j) := by
    intro z hz i j
    exact (hcast_form_c (hF5_emb z)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single i 1) : Coord5)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single j 1) : Coord5)).trans
      (congrArg₂ (fun (u₁ u₂ : Coord5) => S.g.form (ψ z) u₁ u₂) (hF5_deriv z hz i) (hF5_deriv z hz j))
  constructor
  · intro i j
    have hsm5 := smooth_pullback_form_on S hU5_open hF5_sm (Pi.single i 1) (Pi.single j 1)
    have hcomp := hsm5.comp emb25CLM.contDiff.contDiffOn (fun z hz => by simpa [U5, emb25CLM] using hz)
    exact hcomp.congr fun z hz => (hform_eq z hz i j).symm
  · intro z hz i j
    have hz' : (z.1, -z.2) ∈ R₀ := ⟨hz.1, ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩
    have hz5 : emb25CLM z ∈ U5 := by simpa [U5, emb25CLM] using hz
    have hz5' : emb25CLM (z.1, -z.2) ∈ U5 := by simpa [U5, emb25CLM] using hz'
    rw [← hform_eq (z.1, -z.2) hz' i j, ← hform_eq z hz i j]
    let φ_π : S.M → S.M := S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi)
    have hev : φ_π ∘ F5 =ᶠ[𝓝 (emb25CLM z)] F5 ∘ refl5CLM := by
      filter_upwards [hU5_open.mem_nhds hz5] with x hx
      simp only [Function.comp_apply, F5, φ_π, refl5CLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← S.flow_comm, ← S.axial_add, add_comm ((v.1 : ℝ) * Real.pi),
        add_comm ((v.2 : ℝ) * Real.pi), S.axial_add, hψ_refl (x 3, x 4) hx]
    have hR5_emb : refl5CLM (emb25CLM z) = emb25CLM (z.1, -z.2) := by
      ext k; fin_cases k <;> simp [refl5CLM, emb25CLM]
    have hmd_F5 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) :=
      (hF5_sm.contMDiffAt (hU5_open.mem_nhds hz5)).mdifferentiableAt (by simp)
    have hmd_F5' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (refl5CLM (emb25CLM z)) := by
      rw [hR5_emb]
      exact (hF5_sm.contMDiffAt (hU5_open.mem_nhds hz5')).mdifferentiableAt (by simp)
    have hmd_φ : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) φ_π (F5 (emb25CLM z)) :=
      (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk
        contMDiff_id)).contMDiffAt.mdifferentiableAt (by simp)
    have hmd_R5 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) refl5CLM (emb25CLM z) :=
      refl5CLM.differentiableAt.mdifferentiableAt
    have hR5_single : ∀ k : Fin 5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) refl5CLM (emb25CLM z) (Pi.single k 1) =
          (if k = 4 then (-1 : ℝ) else 1) • Pi.single k 1 := fun k => by
      rw [mfderiv_eq_fderiv_apply, refl5CLM.fderiv]
      change refl5CLM (Pi.single k (1 : ℝ)) =
        (if k = 4 then (-1 : ℝ) else 1) • (Pi.single k (1 : ℝ) : Coord5)
      ext m; fin_cases k <;> fin_cases m <;> simp [refl5CLM]
    have hpt_eq : φ_π (F5 (emb25CLM z)) = F5 (emb25CLM (z.1, -z.2)) := by
      rw [← hR5_emb]; exact hev.self_of_nhds
    have hcast_pt_c : ∀ {a b : Coord5} (_hab : a = b) (v₅ : Coord5),
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 a v₅ : Coord5) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 b v₅ := by
      rintro a _ rfl v₅; rfl
    have hd_eq : ∀ k : Fin 5,
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) φ_π (F5 (emb25CLM z))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single k 1)) : Coord5) =
        ((if k = 4 then (-1 : ℝ) else 1) •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM (z.1, -z.2)) (Pi.single k 1) : Coord5) := by
      intro k
      have h1 : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (φ_π ∘ F5) (emb25CLM z) (Pi.single k 1) : Coord5) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) φ_π (F5 (emb25CLM z))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single k 1)) :=
        mfderiv_comp_apply_model hmd_φ hmd_F5 (Pi.single k 1)
      have h2 : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (F5 ∘ refl5CLM) (emb25CLM z) (Pi.single k 1) : Coord5) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (refl5CLM (emb25CLM z))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) refl5CLM (emb25CLM z) (Pi.single k 1)) :=
        mfderiv_comp_apply_model hmd_F5' hmd_R5 (Pi.single k 1)
      have h4 : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (φ_π ∘ F5) (emb25CLM z) (Pi.single k 1) : Coord5) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (F5 ∘ refl5CLM) (emb25CLM z) (Pi.single k 1) :=
        congrArg (fun L => (L (Pi.single k (1 : ℝ) : Coord5) : Coord5))
          (hev.mfderiv_eq (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)))
      have h3 : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (refl5CLM (emb25CLM z))
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) refl5CLM (emb25CLM z) (Pi.single k 1)) : Coord5) =
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM (z.1, -z.2))
            ((if k = 4 then (-1 : ℝ) else 1) •
              (Pi.single k (1 : ℝ) : TangentSpace 𝓘(ℝ, Coord5) (emb25CLM (z.1, -z.2)))) : Coord5) :=
        (hcast_pt_c hR5_emb _).trans
          (congrArg (fun v₅ : Coord5 =>
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM (z.1, -z.2)) v₅ : Coord5)) (hR5_single k))
      have h5 : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM (z.1, -z.2))
            ((if k = 4 then (-1 : ℝ) else 1) •
              (Pi.single k (1 : ℝ) : TangentSpace 𝓘(ℝ, Coord5) (emb25CLM (z.1, -z.2)))) : Coord5) =
          (if k = 4 then (-1 : ℝ) else 1) •
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM (z.1, -z.2)) (Pi.single k 1) : Coord5) :=
        map_smul (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM (z.1, -z.2)))
          (if k = 4 then (-1 : ℝ) else 1) (Pi.single k (1 : ℝ))
      exact h1.symm.trans (h4.trans (h2.trans (h3.trans h5)))
    have hisom := S.axial_isom ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (F5 (emb25CLM z))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single j 1))
    have hstep : S.g.form (S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (F5 (emb25CLM z)))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5)
          (S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi)) (F5 (emb25CLM z))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single i 1)))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5)
          (S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi)) (F5 (emb25CLM z))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single j 1))) =
      S.g.form (F5 (emb25CLM (z.1, -z.2)))
        ((if i = 4 then (-1 : ℝ) else 1) •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM (z.1, -z.2)) (Pi.single i 1))
        ((if j = 4 then (-1 : ℝ) else 1) •
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM (z.1, -z.2)) (Pi.single j 1)) :=
      (hcast_form_c hpt_eq _ _).trans
        (congrArg₂ (fun (u₁ u₂ : Coord5) => S.g.form (F5 (emb25CLM (z.1, -z.2))) u₁ u₂)
          (hd_eq i) (hd_eq j))
    have hstep2 : S.g.form (F5 (emb25CLM z))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM z) (Pi.single j 1)) =
      ((if i = 4 then (-1 : ℝ) else 1) * (if j = 4 then (-1 : ℝ) else 1)) *
        S.g.form (F5 (emb25CLM (z.1, -z.2)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM (z.1, -z.2)) (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 (emb25CLM (z.1, -z.2)) (Pi.single j 1)) := by
      rw [← hisom, hstep, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [hstep2]
    split_ifs <;> ring

/-- Packages `xFn` via line integration of `sgn · *_q y` into a `CornerSliceModel c2.w x0`. -/
private theorem buildPoleCornerSliceModel
    (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1)
    {x0 δ : ℝ} {U : Set Plane} {P : Mat}
    {a00 a01 a02 a11 a12 a22 : Plane → ℝ} {q : Plane → BaseMat} {σ : Plane → S.M}
    (hδ : 0 < δ) (hU_open : IsOpen U) (hbox_sub : Icc 0 δ ×ˢ Icc 0 δ ⊆ U)
    (hP_det : P.det ≠ 0)
    (ha00 : ContDiffOn ℝ ∞ a00 U) (ha01 : ContDiffOn ℝ ∞ a01 U)
    (ha02 : ContDiffOn ℝ ∞ a02 U) (ha11 : ContDiffOn ℝ ∞ a11 U)
    (ha12 : ContDiffOn ℝ ∞ a12 U) (ha22 : ContDiffOn ℝ ∞ a22 U)
    (hDin_neg : ∀ z ∈ U,
      scaledCornerInnerDet (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2 < 0)
    (hq_sm : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z => q z i j) U)
    (hq_pos : ∀ z ∈ U, IsPosDef2 (q z))
    (hq01_u0 : ∀ v ∈ Icc 0 δ, q (0, v) 0 1 = 0)
    (hq01_v0 : ∀ u ∈ Icc 0 δ, q (u, 0) 0 1 = 0)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hσ_reg : ∀ z ∈ Ioo 0 δ ×ˢ Ioo 0 δ, σ z ∈ regularExterior S)
    (hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ (Ioo 0 δ ×ˢ Ioo 0 δ))
    (hy_eq : ∀ z ∈ Ioo 0 δ ×ˢ Ioo 0 δ,
      (c2.orbitMap (σ z)).1 =
        2 * z.1 * z.2 * Real.sqrt (-(scaledCornerInnerDet (a00 z) (a01 z) (a02 z)
          (a11 z) (a12 z) (a22 z) z.1 z.2)))
    (hhodge : ∀ z ∈ Ioo 0 δ ×ˢ Ioo 0 δ, ∀ a : Fin 2,
      partialP a (fun w => (c2.orbitMap (σ w)).2) z =
        sgn * hodgeStar q (fun z' => 2 * z'.1 * z'.2 *
          Real.sqrt (-(scaledCornerInnerDet (a00 z') (a01 z') (a02 z')
            (a11 z') (a12 z') (a22 z') z'.1 z'.2))) z a)
    (hgram : ∀ z ∈ Ioo 0 δ ×ˢ Ioo 0 δ,
      c2.w.g (c2.orbitMap (σ z)) =
        Pᵀ * scaledCornerMat (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2 * P)
    (hlim_diag : Tendsto (fun ε : ℝ => (c2.orbitMap (σ (ε, ε))).2) (𝓝[>] 0) (𝓝 x0)) :
    ∃ C : CornerSliceModel c2.w x0,
      C.P = P ∧ C.a00 = a00 ∧ C.a01 = a01 ∧ C.a02 = a02 ∧
      C.a11 = a11 ∧ C.a12 = a12 ∧ C.a22 = a22 := by
  let O : Set Plane := Ioo 0 δ ×ˢ Ioo 0 δ
  have hO_open : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  let K : Set Plane := Icc 0 δ ×ˢ Icc 0 δ
  let Din : Plane → ℝ := fun z =>
    scaledCornerInnerDet (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2
  let yFn : Plane → ℝ := fun z => 2 * z.1 * z.2 * Real.sqrt (-Din z)
  have hDin_sm : ContDiffOn ℝ ∞ Din U := by
    unfold Din scaledCornerInnerDet
    have h1 := contDiffOn_fst (𝕜 := ℝ) (n := ∞) (s := U)
    have h2 := contDiffOn_snd (𝕜 := ℝ) (n := ∞) (s := U)
    exact ((((ha00.mul ha11).mul ha22).sub
      (((h2.pow 2).mul ha00).mul (ha12.pow 2))).sub
      (((h1.pow 2).mul ha11).mul (ha02.pow 2))).add
      (((((contDiffOn_const.mul (h1.pow 2)).mul (h2.pow 2)).mul ha01).mul ha02).mul ha12)
      |>.sub ((((h1.pow 2).mul (h2.pow 2)).mul (ha01.pow 2)).mul ha22)
  have hyFn_sm : ContDiffOn ℝ ∞ yFn U := by
    have hsqrt : ContDiffOn ℝ ∞ (fun z => Real.sqrt (-Din z)) U :=
      hDin_sm.neg.sqrt fun z hz => (neg_pos.mpr (hDin_neg z hz)).ne'
    exact (((contDiffOn_const.mul contDiffOn_fst).mul contDiffOn_snd).mul hsqrt)
  let h₀ : Plane → ℝ := fun z => sgn * hodgeStar q yFn z 0
  let h₁ : Plane → ℝ := fun z => sgn * hodgeStar q yFn z 1
  have hpartial_cont : ∀ a : Fin 2, ContinuousOn (partialP a yFn) U := by
    intro a
    have hfd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ yFn z) U := by
      have h := hyFn_sm.fderiv_of_isOpen hU_open (m := ∞) (by simp)
      exact h
    have hcont : ContinuousOn (fun z => (fderiv ℝ yFn z) (dir a)) U :=
      hfd.continuousOn.clm_apply continuousOn_const
    exact hcont
  have hdet_q_cont : ContinuousOn (fun z => (q z).det) U := by
    have heq : (fun z => (q z).det) = fun z => q z 0 0 * q z 1 1 - q z 0 1 * q z 1 0 := by
      funext z; rw [Matrix.det_fin_two]
    rw [heq]
    exact ((hq_sm 0 0).continuousOn.mul (hq_sm 1 1).continuousOn).sub
      ((hq_sm 0 1).continuousOn.mul (hq_sm 1 0).continuousOn)
  have hsqrt_det_q_cont : ContinuousOn (fun z => Real.sqrt (q z).det) U := hdet_q_cont.sqrt
  have hqinv_cont : ∀ i j : Fin 2, ContinuousOn (fun z => (q z)⁻¹ i j) U := by
    have hdet_ne : ∀ z ∈ U, (q z).det ≠ 0 := fun z hz => (hq_pos z hz).det_pos.ne'
    have hinv_entry : ∀ z (i j : Fin 2),
        (q z)⁻¹ i j = (q z).det⁻¹ * (Matrix.adjugate (q z) i j) := fun z i j => by
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    intro i j
    have heq : (fun z => (q z)⁻¹ i j) =
        fun z => (q z).det⁻¹ * Matrix.adjugate (q z) i j := funext fun z => hinv_entry z i j
    rw [heq]
    refine (hdet_q_cont.inv₀ hdet_ne).mul ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    · exact (hq_sm 1 1).continuousOn
    · exact (hq_sm 0 1).continuousOn.neg
    · exact (hq_sm 1 0).continuousOn.neg
    · exact (hq_sm 0 0).continuousOn
  have h_hodge_cont : ∀ a : Fin 2, ContinuousOn (fun z => sgn * hodgeStar q yFn z a) U := by
    intro a
    fin_cases a
    · exact continuousOn_const.mul (hsqrt_det_q_cont.neg.mul
        (((hqinv_cont 1 0).mul (hpartial_cont 0)).add ((hqinv_cont 1 1).mul (hpartial_cont 1))))
    · exact continuousOn_const.mul (hsqrt_det_q_cont.mul
        (((hqinv_cont 0 0).mul (hpartial_cont 0)).add ((hqinv_cont 0 1).mul (hpartial_cont 1))))
  have hh₀_contK : ContinuousOn h₀ K := (h_hodge_cont 0).mono hbox_sub
  have hh₁_contK : ContinuousOn h₁ K := (h_hodge_cont 1).mono hbox_sub
  let xFn : Plane → ℝ := fun z =>
    x0 + (∫ s in (0 : ℝ)..z.2, h₁ (0, s)) + (∫ r in (0 : ℝ)..z.1, h₀ (r, z.2))
  have hxFn_zero : xFn (0, 0) = x0 := by simp [xFn]
  have hxFn_cont : ContinuousOn xFn K := by
    have h1 : ContinuousOn (fun z : Plane => ∫ s in (0 : ℝ)..z.2, h₁ (0, s)) K := by
      have hint : ContinuousOn (fun v : ℝ => ∫ s in (0 : ℝ)..v, h₁ (0, s)) (Icc 0 δ) := by
        have hcont1 : ContinuousOn (fun s : ℝ => h₁ (0, s)) (Icc 0 δ) :=
          hh₁_contK.comp (continuousOn_const.prodMk continuousOn_id)
            (fun s hs => ⟨⟨le_rfl, hδ.le⟩, hs⟩)
        have hI : IntervalIntegrable (fun s : ℝ => h₁ (0, s)) volume 0 δ :=
          (hcont1.mono (by rw [uIcc_of_le hδ.le])).intervalIntegrable
        exact (intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc).mono
          Icc_subset_uIcc
      exact hint.comp continuousOn_snd (fun _ hz => hz.2)
    have h2 : ContinuousOn (fun z : Plane => ∫ r in (0 : ℝ)..z.1, h₀ (r, z.2)) K :=
      continuousOn_intervalIntegral_horiz hδ hh₀_contK
    exact (continuousOn_const.add h1).add h2
  -- Show `xFn z = (c2.orbitMap (σ z)).2` on `O` via FTC on `[ε, u] × [ε, v]` and `ε → 0⁺`
  let x_orb : Plane → ℝ := fun z => (c2.orbitMap (σ z)).2
  have hx_orb_sm : ContDiffOn ℝ ∞ x_orb O := by
    have hmaps : MapsTo σ O {p ∈ S.exterior | 0 < (c2.orbitMap p).1} := fun z hz => by
      have hreg := hσ_reg z hz
      exact ⟨hreg.1, (c2.orbitMap_pos_iff (σ z) hreg.1).2 hreg.2⟩
    have hcomp := (c2.orbitMap_smooth_regular.comp hσ_sm hmaps).contDiffOn
    exact contDiff_snd.comp_contDiffOn hcomp
  have hxFn_eq_orb : ∀ z ∈ O, xFn z = x_orb z := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have huv_pos : 0 < min u v := lt_min hu.1 hv.1
    have hftc : ∀ ε ∈ Ioo 0 (min u v),
        x_orb (u, v) = x_orb (ε, ε) + (∫ s in ε..v, h₁ (ε, s)) + (∫ r in ε..u, h₀ (r, v)) := by
      intro ε hε
      have hε_u : ε < u := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hε_v : ε < v := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hsegV : ∀ s ∈ uIcc ε v, (ε, s) ∈ O := fun s hs => by
        rw [uIcc_of_le hε_v.le] at hs
        exact ⟨⟨hε.1, lt_trans hε_u hu.2⟩, ⟨lt_of_lt_of_le hε.1 hs.1, lt_of_le_of_lt hs.2 hv.2⟩⟩
      have hsegH : ∀ r ∈ uIcc ε u, (r, v) ∈ O := fun r hr => by
        rw [uIcc_of_le hε_u.le] at hr
        exact ⟨⟨lt_of_lt_of_le hε.1 hr.1, lt_of_le_of_lt hr.2 hu.2⟩, hv⟩
      have hintV : IntervalIntegrable (fun s => h₁ (ε, s)) volume ε v :=
        (hh₁_contK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
          let hsO := hsegV s hs; ⟨Ioo_subset_Icc_self hsO.1, Ioo_subset_Icc_self hsO.2⟩).intervalIntegrable
      have hintH : IntervalIntegrable (fun r => h₀ (r, v)) volume ε u :=
        (hh₀_contK.comp (continuousOn_id.prodMk continuousOn_const) fun r hr =>
          let hrO := hsegH r hr; ⟨Ioo_subset_Icc_self hrO.1, Ioo_subset_Icc_self hrO.2⟩).intervalIntegrable
      have hIV : ∫ s in ε..v, h₁ (ε, s) = x_orb (ε, v) - x_orb (ε, ε) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => x_orb (ε, s))
          (fun s hs => ?_) hintV
        have hsO := hsegV s hs
        have hdiff := (hx_orb_sm.contDiffAt (hO_open.mem_nhds hsO)).differentiableAt (by simp)
        have hd := hdiff.hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_prodMk (hasDerivAt_const s ε) (hasDerivAt_id s))
        have heq : (fderiv ℝ x_orb (ε, s)) (0, 1) = h₁ (ε, s) := hhodge (ε, s) hsO 1
        rw [heq] at hd; exact hd
      have hIH : ∫ r in ε..u, h₀ (r, v) = x_orb (u, v) - x_orb (ε, v) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => x_orb (r, v))
          (fun r hr => ?_) hintH
        have hrO := hsegH r hr
        have hdiff := (hx_orb_sm.contDiffAt (hO_open.mem_nhds hrO)).differentiableAt (by simp)
        have hd := hdiff.hasFDerivAt.comp_hasDerivAt r
          (hasDerivAt_prodMk (hasDerivAt_id r) (hasDerivAt_const r v))
        have heq : (fderiv ℝ x_orb (r, v)) (1, 0) = h₀ (r, v) := hhodge (r, v) hrO 0
        rw [heq] at hd; exact hd
      linarith
    have hT_vert : Tendsto (fun ε : ℝ => ∫ s in ε..v, h₁ (ε, s)) (𝓝[>] 0)
        (𝓝 (∫ s in (0 : ℝ)..v, h₁ (0, s))) :=
      tendsto_intervalIntegral_diag_vert hδ hv.1 hv.2.le hh₁_contK
    have hT_horiz : Tendsto (fun ε : ℝ => ∫ r in ε..u, h₀ (r, v)) (𝓝[>] 0)
        (𝓝 (∫ r in (0 : ℝ)..u, h₀ (r, v))) := by
      have hcont_h0 : ContinuousOn (fun r : ℝ => h₀ (r, v)) (Icc 0 δ) :=
        hh₀_contK.comp (continuousOn_id.prodMk continuousOn_const)
          (fun r hr => ⟨hr, Ioo_subset_Icc_self hv⟩)
      have hprim : ContinuousOn (fun t : ℝ => ∫ r in (0 : ℝ)..t, h₀ (r, v)) (Icc 0 δ) := by
        have hI : IntervalIntegrable (fun r : ℝ => h₀ (r, v)) volume 0 δ :=
          (hcont_h0.mono (by rw [uIcc_of_le hδ.le])).intervalIntegrable
        exact (intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc).mono
          Icc_subset_uIcc
      have h0 : Tendsto (fun ε : ℝ => ∫ r in (0 : ℝ)..ε, h₀ (r, v)) (𝓝[>] 0) (𝓝 0) := by
        have hnhds : Icc (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) :=
          Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) Ioo_subset_Icc_self
        have h' := (hprim 0 ⟨le_rfl, hδ.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hnhds)
        simpa using h'
      have hsub := tendsto_const_nhds (x := ∫ r in (0 : ℝ)..u, h₀ (r, v)) |>.sub h0
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with ε hε
      have h1 : IntervalIntegrable (fun r => h₀ (r, v)) volume 0 ε :=
        (hcont_h0.mono (uIcc_subset_Icc ⟨le_rfl, hδ.le⟩ ⟨hε.1.le, le_trans hε.2.le hu.2.le⟩)).intervalIntegrable
      have h2 : IntervalIntegrable (fun r => h₀ (r, v)) volume ε u :=
        (hcont_h0.mono (uIcc_subset_Icc ⟨hε.1.le, le_trans hε.2.le hu.2.le⟩ (Ioo_subset_Icc_self hu))).intervalIntegrable
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hT_sum := (hlim_diag.add hT_vert).add hT_horiz
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        x_orb (u, v) = x_orb (ε, ε) + (∫ s in ε..v, h₁ (ε, s)) + (∫ r in ε..u, h₀ (r, v)) := by
      filter_upwards [Ioo_mem_nhdsGT huv_pos] with ε hε
      exact hftc ε hε
    exact tendsto_nhds_unique hT_sum (tendsto_const_nhds.congr' hev)
  refine ⟨{
    δ := δ
    δ_pos := hδ
    U := U
    U_open := hU_open
    box_sub := hbox_sub
    P := P
    P_det_ne := hP_det
    a00 := a00
    a01 := a01
    a02 := a02
    a11 := a11
    a12 := a12
    a22 := a22
    a00_sm := ha00.of_le (by simp)
    a01_sm := ha01.of_le (by simp)
    a02_sm := ha02.of_le (by simp)
    a11_sm := ha11.of_le (by simp)
    a12_sm := ha12.of_le (by simp)
    a22_sm := ha22.of_le (by simp)
    innerDet_neg := fun z hz => hDin_neg z (hbox_sub hz)
    q := q
    q_sm := fun i j => (hq_sm i j).of_le (by simp)
    q_posDef := fun z hz => hq_pos z (hbox_sub hz)
    q01_u0 := hq01_u0
    q01_v0 := hq01_v0
    x := xFn
    x_cont := hxFn_cont
    x_zero := hxFn_zero
    x_diff := fun z hz => by
      have hev : xFn =ᶠ[𝓝 z] x_orb :=
        Filter.mem_of_superset (hO_open.mem_nhds hz) hxFn_eq_orb
      exact ((hx_orb_sm.contDiffAt (hO_open.mem_nhds hz)).differentiableAt (by simp)).congr_of_eventuallyEq hev
    sgn := sgn
    sgn_pm := hsgn
    hodge_eq := fun z hz a => by
      have hev : xFn =ᶠ[𝓝 z] x_orb :=
        Filter.mem_of_superset (hO_open.mem_nhds hz) hxFn_eq_orb
      have hfd : fderiv ℝ xFn z = fderiv ℝ x_orb z := hev.fderiv_eq
      change (fderiv ℝ xFn z) (dir a) = _
      rw [hfd]
      exact hhodge z hz a
    gram_eq := fun z hz => by
      rw [hxFn_eq_orb z hz, ← hy_eq z hz]
      exact hgram z hz }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma poleCollar_e_ρ0 (S : SmoothVacuumBlackHoleExterior)
    {γ_loc : ℝ → S.H} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hψ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞
      (fun z : Plane => S.sliceCollar.map (z.1, γ_loc z.2)) (Ioo (-ε₀) ε₀ ×ˢ Ioo (-ε₀) ε₀)) :
    mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5)
        (fun z : Plane => S.sliceCollar.map (z.1, γ_loc z.2)) (0, 0) (1, 0) =
      mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, γ_loc 0) (1, 0) := by
  let R₀ : Set Plane := Ioo (-ε₀) ε₀ ×ˢ Ioo (-ε₀) ε₀
  have hR₀_open : IsOpen R₀ := isOpen_Ioo.prod isOpen_Ioo
  let ψ : Plane → S.M := fun z => S.sliceCollar.map (z.1, γ_loc z.2)
  have h1 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ (0, 0) (1, 0) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        (S.sliceCollar.map ∘ fun ρ : ℝ => mkHC S ρ (γ_loc 0)) 0 (1 : ℝ) := by
    have hmd_ψ := (hψ_sm.contMDiffAt (hR₀_open.mem_nhds
      (⟨⟨neg_lt_zero.mpr hε₀, hε₀⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩ : ((0, 0) : Plane) ∈ R₀))).mdifferentiableAt (by simp)
    have hhd : HasDerivAt (fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane)) (1, 0) 0 :=
      hasDerivAt_prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane)) 0 (1 : ℝ) = (1, 0) := by
      rw [mfderiv_eq_fderiv_apply, hhd.hasFDerivAt.fderiv]; simp; rfl
    have hcomp := mfderiv_comp_apply_model (f := ψ) (g := fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane))
      hmd_ψ hhd.differentiableAt.mdifferentiableAt 1
    rw [hd] at hcomp; exact hcomp.symm
  have hmd_ρ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3)
      (fun ρ : ℝ => mkHC S ρ (γ_loc 0)) 0 :=
    ((contMDiffOn_horizonCylinder (S := S) contMDiffOn_id contMDiffOn_const).contMDiffAt
      Filter.univ_mem).mdifferentiableAt (by simp)
  have hmd_col : MDifferentiableAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, γ_loc 0) :=
    S.sliceCollar.embedded.isImmersion.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hd_ρ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3)
      (fun ρ : ℝ => mkHC S ρ (γ_loc 0)) 0 (1 : ℝ) = ((1 : ℝ), (0 : Vec3)) := by
    have hmd_p : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ × Vec3)
        (prodToCyl S) (0, γ_loc 0) :=
      (contMDiff_prodToCyl S).contMDiffAt.mdifferentiableAt (by simp)
    have hmd_1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (0 : ℝ) := mdifferentiableAt_id
    have hmd_2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (fun _ : ℝ => γ_loc 0) (0 : ℝ) :=
      mdifferentiableAt_const
    have hmd_pair : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec3))
        (fun ρ : ℝ => ((id : ℝ → ℝ) ρ, γ_loc 0)) (0 : ℝ) := hmd_1.prodMk hmd_2
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3)
      (prodToCyl S ∘ fun ρ : ℝ => ((id : ℝ → ℝ) ρ, γ_loc 0)) (0 : ℝ) (1 : ℝ) = _
    rw [mfderiv_comp_apply_model (f := prodToCyl S)
      (g := fun ρ : ℝ => ((id : ℝ → ℝ) ρ, γ_loc 0)) hmd_p hmd_pair 1,
      mfderiv_prodToCyl, mfderiv_prodMk hmd_1 hmd_2]
    simp only [mfderiv_id, mfderiv_const]; rfl
  rw [h1, mfderiv_comp_apply_model (f := S.sliceCollar.map) (g := fun ρ : ℝ => mkHC S ρ (γ_loc 0))
    hmd_col hmd_ρ 1, hd_ρ]; rfl

private lemma poleCollar_e_t0 (S : SmoothVacuumBlackHoleExterior)
    {γ_loc : ℝ → S.H} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hψ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞
      (fun z : Plane => S.sliceCollar.map (z.1, γ_loc z.2)) (Ioo (-ε₀) ε₀ ×ˢ Ioo (-ε₀) ε₀)) :
    ∀ t ∈ Ioo (-ε₀) ε₀,
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5)
          (fun z : Plane => S.sliceCollar.map (z.1, γ_loc z.2)) (0, t) (0, 1) =
        (show S.sliceCollar.map (0, γ_loc t) = S.horizonEmb (γ_loc t) from S.sliceCollar_zero (γ_loc t)).symm ▸
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) t (1 : ℝ) := by
  let R₀ : Set Plane := Ioo (-ε₀) ε₀ ×ˢ Ioo (-ε₀) ε₀
  have hR₀_open : IsOpen R₀ := isOpen_Ioo.prod isOpen_Ioo
  let ψ : Plane → S.M := fun z => S.sliceCollar.map (z.1, γ_loc z.2)
  intro t ht
  have hmd_ψ := (hψ_sm.contMDiffAt (hR₀_open.mem_nhds
    (⟨⟨neg_lt_zero.mpr hε₀, hε₀⟩, ht⟩ : ((0, t) : Plane) ∈ R₀))).mdifferentiableAt (by simp)
  have hhd : HasDerivAt (fun s : ℝ => (((0 : ℝ), s) : Plane)) (0, 1) t :=
    hasDerivAt_prodMk (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id t)
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (fun s : ℝ => (((0 : ℝ), s) : Plane)) t (1 : ℝ) = (0, 1) := by
    rw [mfderiv_eq_fderiv_apply, hhd.hasFDerivAt.fderiv]; simp; rfl
  have hcomp := mfderiv_comp_apply_model (f := ψ) (g := fun s : ℝ => (((0 : ℝ), s) : Plane))
    hmd_ψ hhd.differentiableAt.mdifferentiableAt 1
  rw [hd] at hcomp
  have hfun : (ψ ∘ fun s : ℝ => (((0 : ℝ), s) : Plane)) = S.horizonEmb ∘ γ_loc := by
    funext s; exact S.sliceCollar_zero (γ_loc s)
  rw [← hcomp]
  have hsub : ∀ (g₁ g₂ : ℝ → S.M) (heq : g₁ = g₂),
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g₁ t (1 : ℝ) =
        (congrFun heq t).symm ▸ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g₂ t (1 : ℝ) := by
    rintro g₁ _ rfl; rfl
  exact hsub _ _ hfun

private theorem horizonPole_gram_hadamard (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (hκ : 0 < S.κ)
    (v w : ℤ × ℤ) (hw_det : v.1 * w.2 - v.2 * w.1 = 1)
    (γ_loc : ℝ → S.H) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_loc (Ioo (-ε₀) ε₀))
    (hγ_pole : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_loc 0)) +
      (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_loc 0)) = 0)
    (hγ_unit : ∀ t ∈ Ioo (-ε₀) ε₀,
      S.g.form (S.horizonEmb (γ_loc t))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) t (1 : ℝ)) = 1)
    (hγ_refl : ∀ t, |t| < ε₀ →
      S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (S.horizonEmb (γ_loc t)) =
        S.horizonEmb (γ_loc (-t))) :
    let R₀ : Set Plane := Ioo (-ε₀) ε₀ ×ˢ Ioo (-ε₀) ε₀
    let ψ : Plane → S.M := fun z => S.sliceCollar.map (z.1, γ_loc z.2)
    let Q : Mat := horizonBasisMat S v w
    let H_raw : Plane → Mat := fun z => Qᵀ * S.killingGram (ψ z) * Q
    ∃ b00 b01 b02 b11 b12 b22 : Plane → ℝ,
      ContDiffOn ℝ ∞ b00 R₀ ∧ ContDiffOn ℝ ∞ b01 R₀ ∧ ContDiffOn ℝ ∞ b02 R₀ ∧
      ContDiffOn ℝ ∞ b11 R₀ ∧ ContDiffOn ℝ ∞ b12 R₀ ∧ ContDiffOn ℝ ∞ b22 R₀ ∧
      (∀ z ∈ R₀, H_raw z 0 0 = z.1 * b00 z) ∧
      (∀ z ∈ R₀, H_raw z 0 1 = z.1 * z.2 ^ 2 * b01 z) ∧
      (∀ z ∈ R₀, H_raw z 0 2 = z.1 * b02 z) ∧
      (∀ z ∈ R₀, H_raw z 1 1 = z.2 ^ 2 * b11 z) ∧
      (∀ z ∈ R₀, H_raw z 1 2 = z.2 ^ 2 * b12 z) ∧
      (∀ z ∈ R₀, H_raw z 2 2 = b22 z) ∧
      b00 (0, 0) ≠ 0 ∧ 0 < b11 (0, 0) ∧ 0 < b22 (0, 0) := by
  intro R₀ ψ Q H_raw
  have hR₀_open : IsOpen R₀ := isOpen_Ioo.prod isOpen_Ioo
  have hψ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ ψ R₀ := by
    have h1 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ Prod.fst R₀ := contDiff_fst.contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) ∞ (fun z : Plane => γ_loc z.2) R₀ :=
      hγ_sm.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hz => hz.2)
    exact S.sliceCollar.embedded.isImmersion.contMDiff.comp_contMDiffOn
      (contMDiffOn_horizonCylinder (S := S) h1 h2)
  have hψ_refl : ∀ z ∈ R₀,
      S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (ψ z) = ψ (z.1, -z.2) := fun z hz =>
    S.sliceCollar_axial ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) z.1
      (γ_loc z.2) (γ_loc (-z.2)) (hγ_refl z.2 (abs_lt.mpr hz.2))
  have hV_t0 : ∀ ρ : ℝ,
      (v.1 : ℝ) • S.Φ₁ (ψ (ρ, 0)) + (v.2 : ℝ) • S.Φ₂ (ψ (ρ, 0)) = 0 := by
    intro ρ
    have hfix_H := axialFlow_eq_self_of_vec_eq_zero S hγ_pole
    have hfix_ρ : ∀ θ : ℝ,
        S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (ψ (ρ, 0)) = ψ (ρ, 0) := fun θ =>
      S.sliceCollar_axial ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) ρ (γ_loc 0) (γ_loc 0) (hfix_H θ)
    rw [← mfderiv_axialFlow_ray S (v.1 : ℝ) (v.2 : ℝ) (ψ (ρ, 0))]
    have hconst : (fun θ : ℝ => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (ψ (ρ, 0))) =
        fun _ => ψ (ρ, 0) := funext hfix_ρ
    rw [hconst, mfderiv_const]; rfl
  let E_H : ∀ z : Plane, Fin 3 → TangentSpace 𝓘(ℝ, Coord5) (ψ z) := fun z =>
    ![S.horizon.generator (ψ z),
      (v.1 : ℝ) • S.Φ₁ (ψ z) + (v.2 : ℝ) • S.Φ₂ (ψ z),
      (w.1 : ℝ) • S.Φ₁ (ψ z) + (w.2 : ℝ) • S.Φ₂ (ψ z)]
  have hH_raw_entry : ∀ z (i j : Fin 3),
      H_raw z i j = S.g.form (ψ z) (E_H z i) (E_H z j) := by
    intro z i j
    have hKE : ∀ a : Fin 3, ∑ k : Fin 3,
        Q k a • (![S.T (ψ z), S.Φ₁ (ψ z), S.Φ₂ (ψ z)] : Fin 3 → _) k = E_H z a := fun a => by
      match a with
      | 0 => simp [Fin.sum_univ_three, Q, horizonBasisMat, E_H, S.horizon_generator_eq, add_assoc]
      | 1 => simp [Fin.sum_univ_three, Q, horizonBasisMat, E_H]
      | 2 => simp [Fin.sum_univ_three, Q, horizonBasisMat, E_H]
    rw [← hKE i, ← hKE j]
    simp only [H_raw, Matrix.mul_apply, Matrix.transpose_apply, SmoothVacuumBlackHoleExterior.killingGram,
      Matrix.of_apply, Fin.sum_univ_three, map_add, map_smul, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul]
    ring
  have hH_raw_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun z => H_raw z i j) R₀ := by
    intro i j
    have hfun : (fun z => H_raw z i j) =
        fun z => ∑ a : Fin 3, ∑ b : Fin 3, Q a i * S.killingGram (ψ z) a b * Q b j := by
      funext z
      simp only [H_raw, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfun]
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
    have hgram_sm : ContDiffOn ℝ ∞ (fun z => S.killingGram (ψ z) a b) R₀ :=
      ((smooth_killingGram_entry S a b).comp_contMDiffOn hψ_sm).contDiffOn
    exact (contDiffOn_const.mul hgram_sm).mul contDiffOn_const
  have hH_raw_even : ∀ z ∈ R₀, ∀ i j : Fin 3, H_raw (z.1, -z.2) i j = H_raw z i j := by
    intro z hz i j; dsimp only [H_raw]; rw [← hψ_refl z hz, killingGram_axial]
  have hH_raw_ρ0 : ∀ t ∈ Ioo (-ε₀) ε₀, H_raw (0, t) 0 0 = 0 ∧ H_raw (0, t) 0 1 = 0 ∧
      H_raw (0, t) 0 2 = 0 := by
    intro t _
    have hψ0 : ψ (0, t) = S.horizonEmb (γ_loc t) := S.sliceCollar_zero (γ_loc t)
    have hnull : S.g.form (S.horizonEmb (γ_loc t)) (S.horizon.generator (S.horizonEmb (γ_loc t)))
        (S.horizon.generator (S.horizonEmb (γ_loc t))) = 0 := by
      have h := S.horizon.generator_null (0, γ_loc t)
      rwa [S.horizon_map_eq, S.station_zero] at h
    have ho1 := horizon_form_K_Φ₁ S (γ_loc t)
    have ho2 := horizon_form_K_Φ₂ S (γ_loc t)
    have hcast_g : ∀ (X Y : ∀ p : S.M, TangentSpace 𝓘(ℝ, Coord5) p) {p q : S.M} (_hpq : p = q),
        S.g.form p (X p) (Y p) = S.g.form q (X q) (Y q) := by
      rintro X Y p _ rfl; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hH_raw_entry]
      change S.g.form (ψ (0, t)) (S.horizon.generator (ψ (0, t))) (S.horizon.generator (ψ (0, t))) = 0
      rw [hcast_g S.horizon.generator S.horizon.generator hψ0]; exact hnull
    · rw [hH_raw_entry]
      change S.g.form (ψ (0, t)) (S.horizon.generator (ψ (0, t)))
        ((v.1 : ℝ) • S.Φ₁ (ψ (0, t)) + (v.2 : ℝ) • S.Φ₂ (ψ (0, t))) = 0
      rw [hcast_g S.horizon.generator (fun p => (v.1 : ℝ) • S.Φ₁ p + (v.2 : ℝ) • S.Φ₂ p) hψ0,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ho1, ho2]; ring
    · rw [hH_raw_entry]
      change S.g.form (ψ (0, t)) (S.horizon.generator (ψ (0, t)))
        ((w.1 : ℝ) • S.Φ₁ (ψ (0, t)) + (w.2 : ℝ) • S.Φ₂ (ψ (0, t))) = 0
      rw [hcast_g S.horizon.generator (fun p => (w.1 : ℝ) • S.Φ₁ p + (w.2 : ℝ) • S.Φ₂ p) hψ0,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ho1, ho2]; ring
  have hH_raw_t0 : ∀ ρ ∈ Ioo (-ε₀) ε₀, H_raw (ρ, 0) 0 1 = 0 ∧ H_raw (ρ, 0) 1 1 = 0 ∧
      H_raw (ρ, 0) 1 2 = 0 := by
    intro ρ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hH_raw_entry]; change S.g.form _ _ ((v.1 : ℝ) • _ + (v.2 : ℝ) • _) = 0
      rw [hV_t0 ρ, map_zero]
    · rw [hH_raw_entry]; change S.g.form _ ((v.1 : ℝ) • _ + (v.2 : ℝ) • _) _ = 0
      rw [hV_t0 ρ, map_zero, _root_.zero_apply]
    · rw [hH_raw_entry]; change S.g.form _ ((v.1 : ℝ) • _ + (v.2 : ℝ) • _) _ = 0
      rw [hV_t0 ρ, map_zero, _root_.zero_apply]
  have ⟨hb00_sm, hb00_eq, hb00_0⟩ :=
    hadamard_div_u hε₀ hε₀ (hH_raw_sm 0 0) (fun t ht => (hH_raw_ρ0 t ht).1)
  have ⟨hb02_sm, hb02_eq, _⟩ :=
    hadamard_div_u hε₀ hε₀ (hH_raw_sm 0 2) (fun t ht => (hH_raw_ρ0 t ht).2.2)
  have ⟨hf01_sm, hf01_eq, _⟩ :=
    hadamard_div_u hε₀ hε₀ (hH_raw_sm 0 1) (fun t ht => (hH_raw_ρ0 t ht).2.1)
  let f01 : Plane → ℝ := fun z => ∫ s in (0 : ℝ)..1, partialP 0 (fun w => H_raw w 0 1) (s * z.1, z.2)
  have hf01_even : ∀ u ∈ Ioo (-ε₀) ε₀, ∀ v' ∈ Ioo (-ε₀) ε₀, f01 (u, -v') = f01 (u, v') := by
    intro u hu v' hv'
    dsimp only [f01]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have hsu : s * u ∈ Ioo (-ε₀) ε₀ :=
      ⟨by nlinarith [hu.1, hu.2, hs.1, hs.2], by nlinarith [hu.1, hu.2, hs.1, hs.2]⟩
    have h := partialP_0_neg_v (s := 1) (hH_raw_sm 0 1)
      (fun u' hu' v'' hv'' => by simpa using hH_raw_even (u', v'') ⟨hu', hv''⟩ 0 1) hsu hv'
    simpa using h
  have hf01_t0 : ∀ ρ ∈ Ioo (-ε₀) ε₀, f01 (ρ, 0) = 0 := fun ρ hρ => by
    dsimp only [f01]
    have hzero : ∀ s ∈ uIcc (0 : ℝ) 1, partialP 0 (fun w => H_raw w 0 1) (s * ρ, 0) = 0 := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hsr : s * ρ ∈ Ioo (-ε₀) ε₀ :=
        ⟨by nlinarith [hρ.1, hρ.2, hs.1, hs.2], by nlinarith [hρ.1, hρ.2, hs.1, hs.2]⟩
      have hev : (fun r => H_raw (r, 0) 0 1) =ᶠ[𝓝 (s * ρ)] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hsr] with r hr; exact (hH_raw_t0 r hr).1
      have hdiff := ((hH_raw_sm 0 1).contDiffAt
        (hR₀_open.mem_nhds (⟨hsr, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩ : ((s * ρ, (0 : ℝ)) : Plane) ∈ R₀))).differentiableAt (by simp)
      have h1 : partialP 0 (fun w => H_raw w 0 1) (s * ρ, 0) =
          deriv (fun r => H_raw (r, 0) 0 1) (s * ρ) :=
        (hdiff.hasFDerivAt.comp_hasDerivAt (s * ρ)
          (hasDerivAt_prodMk (hasDerivAt_id (s * ρ)) (hasDerivAt_const (s * ρ) (0 : ℝ)))).deriv.symm
      rw [h1, hev.deriv_eq, deriv_const]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  obtain ⟨b01, hb01_sm, hb01_eq, _⟩ := hadamard_div_v_sq hε₀ hε₀ hf01_sm hf01_t0 hf01_even
  obtain ⟨b11, hb11_sm, hb11_eq, _⟩ := hadamard_div_v_sq hε₀ hε₀ (hH_raw_sm 1 1)
    (fun ρ hρ => (hH_raw_t0 ρ hρ).2.1) (fun u hu v' hv' => hH_raw_even (u, v') ⟨hu, hv'⟩ 1 1)
  obtain ⟨b12, hb12_sm, hb12_eq, _⟩ := hadamard_div_v_sq hε₀ hε₀ (hH_raw_sm 1 2)
    (fun ρ hρ => (hH_raw_t0 ρ hρ).2.2) (fun u hu v' hv' => hH_raw_even (u, v') ⟨hu, hv'⟩ 1 2)
  let b00 : Plane → ℝ := fun z => ∫ s in (0 : ℝ)..1, partialP 0 (fun w => H_raw w 0 0) (s * z.1, z.2)
  let b02 : Plane → ℝ := fun z => ∫ s in (0 : ℝ)..1, partialP 0 (fun w => H_raw w 0 2) (s * z.1, z.2)
  let b22 : Plane → ℝ := fun z => H_raw z 2 2
  have he_ρ0 := poleCollar_e_ρ0 S hε₀ hψ_sm
  have hb00_0_ne : b00 (0, 0) ≠ 0 := by
    have h0 := hb00_0 0 ⟨neg_lt_zero.mpr hε₀, hε₀⟩
    change b00 (0, 0) = partialP 0 (fun w => H_raw w 0 0) (0, 0) at h0
    rw [h0]
    let K_norm : S.M → ℝ := fun y => S.g.form y (S.horizon.generator y) (S.horizon.generator y)
    have hKn_eq : ∀ ρ : ℝ, K_norm (ψ (ρ, 0)) = H_raw (ρ, 0) 0 0 := fun ρ => by
      rw [hH_raw_entry]; rfl
    have hKn_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ K_norm := by
      have hfun : K_norm = fun y => ∑ a : Fin 3, ∑ b : Fin 3,
          Q a 0 * S.killingGram y a b * Q b 0 := by
        funext y
        have hKE : ∑ k : Fin 3, Q k 0 • (![S.T y, S.Φ₁ y, S.Φ₂ y] : Fin 3 → _) k =
            S.horizon.generator y := by
          simp [Fin.sum_univ_three, Q, horizonBasisMat, S.horizon_generator_eq, add_assoc]
        dsimp only [K_norm]; rw [← hKE]
        simp only [SmoothVacuumBlackHoleExterior.killingGram, Matrix.of_apply, Fin.sum_univ_three,
          map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
        ring
      rw [hfun]
      refine ContMDiff.sum fun a _ => ContMDiff.sum fun b _ => ?_
      have hca : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun _ : S.M => Q a 0) := contMDiff_const
      have hcb : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun _ : S.M => Q b 0) := contMDiff_const
      have h1 : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun y => Q a 0 * S.killingGram y a b) :=
        hca.smul (smooth_killingGram_entry S a b)
      exact (hcb.smul h1).congr fun y => by
        change Q a 0 * S.killingGram y a b * Q b 0 = Q b 0 * (Q a 0 * S.killingGram y a b)
        ring
    have hpart_eq : partialP 0 (fun w => H_raw w 0 0) (0, 0) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) K_norm (S.horizonEmb (γ_loc 0))
          (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, γ_loc 0) (1, 0)) := by
      have hdiff := ((hH_raw_sm 0 0).contDiffAt (hR₀_open.mem_nhds
        (⟨⟨neg_lt_zero.mpr hε₀, hε₀⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩ : ((0, 0) : Plane) ∈ R₀))).differentiableAt (by simp)
      have hhd_arg : HasDerivAt (fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane)) (1, 0) 0 :=
        hasDerivAt_prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      have hhd_line : HasDerivAt (fun ρ => H_raw (ρ, 0) 0 0)
          (partialP 0 (fun w => H_raw w 0 0) (0, 0)) 0 := by
        have h := HasFDerivAt.comp (g := fun w => H_raw w 0 0)
          (f := fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane)) (0 : ℝ) hdiff.hasFDerivAt hhd_arg.hasFDerivAt
        exact h.hasDerivAt.congr_deriv (by simp [partialP, dir])
      have h1 : partialP 0 (fun w => H_raw w 0 0) (0, 0) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (K_norm ∘ (ψ ∘ fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane))) 0 (1 : ℝ) := by
        have hhd_k : HasDerivAt (K_norm ∘ (ψ ∘ fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane)))
            (partialP 0 (fun w => H_raw w 0 0) (0, 0)) 0 := by
          simpa only [Function.comp_def, hKn_eq] using hhd_line
        rw [mfderiv_eq_fderiv_apply, hhd_k.hasFDerivAt.fderiv]; simp
      rw [h1]
      have hmd_ψ := (hψ_sm.contMDiffAt (hR₀_open.mem_nhds
        (⟨⟨neg_lt_zero.mpr hε₀, hε₀⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩ : ((0, 0) : Plane) ∈ R₀))).mdifferentiableAt (by simp)
      have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane)) 0 (1 : ℝ) = (1, 0) := by
        rw [mfderiv_eq_fderiv_apply, hhd_arg.hasFDerivAt.fderiv]; simp; rfl
      have hmd_Kn := (hKn_sm.contMDiffAt (x := ψ (0, 0))).mdifferentiableAt (by simp)
      have hmd_ψline : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
          (ψ ∘ fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane)) (0 : ℝ) :=
        MDifferentiableAt.comp (g := ψ) (f := fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane)) (0 : ℝ)
          hmd_ψ hhd_arg.differentiableAt.mdifferentiableAt
      rw [mfderiv_comp_apply_model (f := K_norm) (g := ψ ∘ fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane))
          hmd_Kn hmd_ψline 1,
        mfderiv_comp_apply_model (f := ψ) (g := fun ρ : ℝ => ((ρ, (0 : ℝ)) : Plane))
          hmd_ψ hhd_arg.differentiableAt.mdifferentiableAt 1, hd]
      rw [he_ρ0]
      have hψ0 : ψ (0, 0) = S.horizonEmb (γ_loc 0) := S.sliceCollar_zero (γ_loc 0)
      have hcast_kn : ∀ {p q : S.M} (_hpq : p = q) (v : Coord5),
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) K_norm p v =
            mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) K_norm q v := by
        rintro p _ rfl v; rfl
      exact hcast_kn hψ0 _
    rw [hpart_eq]
    have hsg := S.horizon_surfaceGravity (0, γ_loc 0)
    dsimp only at hsg
    rw [S.horizon_map_eq, S.station_zero] at hsg
    rw [hsg (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, γ_loc 0) (1, 0))]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hκ.ne') (S.sliceCollar_transverse (γ_loc 0))
  have hb11_0_pos : 0 < b11 (0, 0) := by
    have hb11_cont0 : ContinuousAt (fun t => b11 (0, t)) 0 :=
      (hb11_sm.contDiffAt (hR₀_open.mem_nhds
        (⟨⟨neg_lt_zero.mpr hε₀, hε₀⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩ : ((0, 0) : Plane) ∈ R₀))).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    refine b11_pos_at_pole S hε₀ hγ_sm hγ_pole (hγ_unit 0 ⟨neg_lt_zero.mpr hε₀, hε₀⟩)
      hγ_refl hb11_cont0 fun t ht => ?_
    have h := hb11_eq (0, t) ⟨⟨neg_lt_zero.mpr hε₀, hε₀⟩, ht⟩
    rw [hH_raw_entry (0, t) 1 1] at h
    dsimp only [E_H, ψ] at h
    rw [S.sliceCollar_zero] at h
    exact h
  have hb22_0_pos : 0 < b22 (0, 0) := by
    dsimp only [b22]; rw [hH_raw_entry]
    have hψ0 : ψ (0, 0) = S.horizonEmb (γ_loc 0) := S.sliceCollar_zero (γ_loc 0)
    have hunit : S.g.form (ψ (0, 0)) (S.sliceCollar.normal (0, γ_loc 0))
        (S.sliceCollar.normal (0, γ_loc 0)) = -1 := S.sliceCollar.unit (0, γ_loc 0)
    have horth : S.g.form (ψ (0, 0)) (S.sliceCollar.normal (0, γ_loc 0))
        ((w.1 : ℝ) • S.Φ₁ (ψ (0, 0)) + (w.2 : ℝ) • S.Φ₂ (ψ (0, 0))) = 0 := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        sliceCollar_normal_orth_Φ₁, sliceCollar_normal_orth_Φ₂]; ring
    have hne : (w.1 : ℝ) • S.Φ₁ (ψ (0, 0)) + (w.2 : ℝ) • S.Φ₂ (ψ (0, 0)) ≠ 0 := by
      rw [hψ0]; exact W_ax_ne_zero_at_pole S c1 hw_det hγ_pole
    exact unit_timelike_orth_posDef S (ψ (0, 0)) hunit horth hne
  refine ⟨b00, b01, b02, b11, b12, b22, hb00_sm, hb01_sm, hb02_sm, hb11_sm, hb12_sm,
    hH_raw_sm 2 2, hb00_eq, fun z hz => ?_, hb02_eq, hb11_eq, hb12_eq, fun _ _ => rfl,
    hb00_0_ne, hb11_0_pos, hb22_0_pos⟩
  have h1 := hf01_eq z hz
  have h2 := hb01_eq z hz
  change H_raw z 0 1 = z.1 * f01 z at h1
  change f01 z = z.2 ^ 2 * b01 z at h2
  rw [h1, h2]; ring

/-- Constructs a `CornerSliceModel c2.w x0` at a horizon pole `γ_loc 0` of a nondegenerate
horizon (`0 < S.κ`) whose corner matrix matches the pulled-back Killing Gram matrix at the pole. -/
private theorem horizonPole_cornerSliceModel (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) (hκ : 0 < S.κ)
    (v : ℤ × ℤ) (hv_prim : PrimitiveLatticeVec v)
    (γ_loc : ℝ → S.H) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_loc (Ioo (-ε₀) ε₀))
    (hγ_pole : (v.1 : ℝ) • S.Φ₁ (S.horizonEmb (γ_loc 0)) +
      (v.2 : ℝ) • S.Φ₂ (S.horizonEmb (γ_loc 0)) = 0)
    (hγ_open_reg : ∀ t ∈ Ioo 0 ε₀,
      ∀ c : Fin 2 → ℝ, c 0 • S.Φ₁ (S.horizonEmb (γ_loc t)) +
        c 1 • S.Φ₂ (S.horizonEmb (γ_loc t)) = 0 → c = 0)
    (hγ_orth₁ : ∀ t ∈ Ioo (-ε₀) ε₀,
      S.g.form (S.horizonEmb (γ_loc t))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) t (1 : ℝ))
        (S.Φ₁ (S.horizonEmb (γ_loc t))) = 0)
    (hγ_orth₂ : ∀ t ∈ Ioo (-ε₀) ε₀,
      S.g.form (S.horizonEmb (γ_loc t))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) t (1 : ℝ))
        (S.Φ₂ (S.horizonEmb (γ_loc t))) = 0)
    (hγ_unit : ∀ t ∈ Ioo (-ε₀) ε₀,
      S.g.form (S.horizonEmb (γ_loc t))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) t (1 : ℝ)) = 1)
    (hγ_refl : ∀ t, |t| < ε₀ →
      S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (S.horizonEmb (γ_loc t)) =
        S.horizonEmb (γ_loc (-t)))
    (x0 : ℝ)
    (hlim : Tendsto c2.orbitMap (nhdsWithin (S.horizonEmb (γ_loc 0)) S.exterior) (nhds (0, x0))) :
    ∃ C : CornerSliceModel c2.w x0,
      C.Pᵀ * C.M (0, 0) * C.P =
        (killingBasisMatrix 1 c2.basis)ᵀ * S.killingGram (S.horizonEmb (γ_loc 0)) *
          killingBasisMatrix 1 c2.basis := by
  obtain ⟨w, hw_det⟩ := bezout_vec hv_prim
  let Q : Mat := horizonBasisMat S v w
  have hQ_det : Q.det = 1 := horizonBasisMat_det S hw_det
  have hQ_unit : IsUnit Q.det := by rw [hQ_det]; exact isUnit_one
  have hQ_inv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_unit
  have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_unit
  have hQ_inv_det : Q⁻¹.det = 1 := by
    have h := congrArg Matrix.det hQ_inv_mul
    rw [Matrix.det_mul, hQ_det, mul_one, Matrix.det_one] at h; exact h
  let P : Mat := Q⁻¹ * killingBasisMatrix 1 c2.basis
  have hP_det : P.det ≠ 0 := by
    have hK_det := (killingBasisMatrix_props c2.basis_std_or_swap).2.2
    rw [Matrix.det_mul, hQ_inv_det, one_mul]
    intro h; rw [h] at hK_det; norm_num at hK_det
  let R₀ : Set Plane := Ioo (-ε₀) ε₀ ×ˢ Ioo (-ε₀) ε₀
  have hR₀_open : IsOpen R₀ := isOpen_Ioo.prod isOpen_Ioo
  let ψ : Plane → S.M := fun z => S.sliceCollar.map (z.1, γ_loc z.2)
  have hψ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ ψ R₀ := by
    have h1 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ Prod.fst R₀ := contDiff_fst.contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Vec3) ∞ (fun z : Plane => γ_loc z.2) R₀ :=
      hγ_sm.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hz => hz.2)
    exact S.sliceCollar.embedded.isImmersion.contMDiff.comp_contMDiffOn
      (contMDiffOn_horizonCylinder (S := S) h1 h2)
  have hψ_refl : ∀ z ∈ R₀,
      S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (ψ z) = ψ (z.1, -z.2) := fun z hz =>
    S.sliceCollar_axial ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) z.1
      (γ_loc z.2) (γ_loc (-z.2)) (hγ_refl z.2 (abs_lt.mpr hz.2))
  have hψ_reg : ∀ ρ t : ℝ, 0 < ρ → t ∈ Ioo 0 ε₀ → ψ (ρ, t) ∈ regularExterior S := by
    intro ρ t hρ ht
    refine ⟨S.sliceCollar_pos_mem_exterior ρ (γ_loc t) hρ, fun c hc => ?_⟩
    have hfix := axialFlow_eq_self_of_vec_eq_zero S hc
    have hfix_H : ∀ θ : ℝ,
        S.axialFlow (c 0 * θ) (c 1 * θ) (S.horizonEmb (γ_loc t)) = S.horizonEmb (γ_loc t) := by
      intro θ
      obtain ⟨q', hq'⟩ := axialFlow_mem_horizonEmb_range S (c 0 * θ) (c 1 * θ) (γ_loc t)
      have hcol := S.sliceCollar_axial (c 0 * θ) (c 1 * θ) ρ (γ_loc t) q' hq'
      rw [hfix θ] at hcol
      have hqq : q' = γ_loc t := congrArg Prod.snd
        (S.sliceCollar.embedded.isEmbedding.injective hcol.symm)
      rw [hq', hqq]
    have hderiv : c 0 • S.Φ₁ (S.horizonEmb (γ_loc t)) + c 1 • S.Φ₂ (S.horizonEmb (γ_loc t)) = 0 := by
      rw [← mfderiv_axialFlow_ray S (c 0) (c 1) (S.horizonEmb (γ_loc t))]
      have hconst : (fun θ : ℝ => S.axialFlow (c 0 * θ) (c 1 * θ) (S.horizonEmb (γ_loc t))) =
          fun _ => S.horizonEmb (γ_loc t) := funext hfix_H
      rw [hconst, mfderiv_const]; rfl
    exact hγ_open_reg t ht c hderiv
  have hV_t0 : ∀ ρ : ℝ,
      (v.1 : ℝ) • S.Φ₁ (ψ (ρ, 0)) + (v.2 : ℝ) • S.Φ₂ (ψ (ρ, 0)) = 0 := by
    intro ρ
    have hfix_H := axialFlow_eq_self_of_vec_eq_zero S hγ_pole
    have hfix_ρ : ∀ θ : ℝ,
        S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (ψ (ρ, 0)) = ψ (ρ, 0) := fun θ =>
      S.sliceCollar_axial ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) ρ (γ_loc 0) (γ_loc 0) (hfix_H θ)
    rw [← mfderiv_axialFlow_ray S (v.1 : ℝ) (v.2 : ℝ) (ψ (ρ, 0))]
    have hconst : (fun θ : ℝ => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (ψ (ρ, 0))) =
        fun _ => ψ (ρ, 0) := funext hfix_ρ
    rw [hconst, mfderiv_const]; rfl
  -- Adapted Killing frame `E_H`, raw Gram matrix `H_raw`, and Hadamard factorization
  let E_H : ∀ z : Plane, Fin 3 → TangentSpace 𝓘(ℝ, Coord5) (ψ z) := fun z =>
    ![S.horizon.generator (ψ z),
      (v.1 : ℝ) • S.Φ₁ (ψ z) + (v.2 : ℝ) • S.Φ₂ (ψ z),
      (w.1 : ℝ) • S.Φ₁ (ψ z) + (w.2 : ℝ) • S.Φ₂ (ψ z)]
  let H_raw : Plane → Mat := fun z => Qᵀ * S.killingGram (ψ z) * Q
  obtain ⟨b00, b01, b02, b11, b12, b22, hb00_sm, hb01_sm, hb02_sm, hb11_sm, hb12_sm, hb22_sm,
      hb00_eq, hb01_eq, hb02_eq, hb11_eq, hb12_eq, hb22_eq,
      hb00_0_ne, hb11_0_pos, hb22_0_pos⟩ :=
    horizonPole_gram_hadamard S c1 hκ v w hw_det γ_loc ε₀ hε₀ hγ_sm hγ_pole hγ_unit hγ_refl
  let e_ρ : ∀ z : Plane, TangentSpace 𝓘(ℝ, Coord5) (ψ z) := fun z =>
    mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ z (1, 0)
  let e_t : ∀ z : Plane, TangentSpace 𝓘(ℝ, Coord5) (ψ z) := fun z =>
    mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ z (0, 1)
  have he_ρ0 : e_ρ (0, 0) =
      mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map (0, γ_loc 0) (1, 0) :=
    poleCollar_e_ρ0 S hε₀ hψ_sm
  have he_t0 : ∀ t ∈ Ioo (-ε₀) ε₀,
      e_t (0, t) = (show ψ (0, t) = S.horizonEmb (γ_loc t) from S.sliceCollar_zero (γ_loc t)).symm ▸
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) t (1 : ℝ) :=
    poleCollar_e_t0 S hε₀ hψ_sm
  -- Resolved `(u, v)` coordinates and `a_{ij}`, `Din`
  let r_u : ℝ := Real.sqrt ε₀
  have hr_u_pos : 0 < r_u := Real.sqrt_pos.mpr hε₀
  let U_uv : Set Plane := Ioo (-r_u) r_u ×ˢ Ioo (-ε₀) ε₀
  have hU_uv_open : IsOpen U_uv := isOpen_Ioo.prod isOpen_Ioo
  let sqMap : Plane → Plane := fun z => (z.1 ^ 2, z.2)
  have hsqMap_sm : ContDiff ℝ ∞ sqMap := (contDiff_fst.pow 2).prodMk contDiff_snd
  have hsqMap_maps : MapsTo sqMap U_uv R₀ := fun z hz => by
    have h1 : z.1 ^ 2 < ε₀ := by
      have habs : |z.1| < Real.sqrt ε₀ := abs_lt.mpr hz.1
      have hsq : |z.1| ^ 2 < (Real.sqrt ε₀) ^ 2 := by nlinarith [abs_nonneg z.1]
      rwa [sq_abs, Real.sq_sqrt hε₀.le] at hsq
    exact ⟨⟨by linarith [sq_nonneg z.1], h1⟩, hz.2⟩
  let a00 : Plane → ℝ := b00 ∘ sqMap
  let a01 : Plane → ℝ := b01 ∘ sqMap
  let a02 : Plane → ℝ := b02 ∘ sqMap
  let a11 : Plane → ℝ := b11 ∘ sqMap
  let a12 : Plane → ℝ := b12 ∘ sqMap
  let a22 : Plane → ℝ := b22 ∘ sqMap
  have ha00_sm : ContDiffOn ℝ ∞ a00 U_uv := hb00_sm.comp hsqMap_sm.contDiffOn hsqMap_maps
  have ha01_sm : ContDiffOn ℝ ∞ a01 U_uv := hb01_sm.comp hsqMap_sm.contDiffOn hsqMap_maps
  have ha02_sm : ContDiffOn ℝ ∞ a02 U_uv := hb02_sm.comp hsqMap_sm.contDiffOn hsqMap_maps
  have ha11_sm : ContDiffOn ℝ ∞ a11 U_uv := hb11_sm.comp hsqMap_sm.contDiffOn hsqMap_maps
  have ha12_sm : ContDiffOn ℝ ∞ a12 U_uv := hb12_sm.comp hsqMap_sm.contDiffOn hsqMap_maps
  have ha22_sm : ContDiffOn ℝ ∞ a22 U_uv := hb22_sm.comp hsqMap_sm.contDiffOn hsqMap_maps
  let σ : Plane → S.M := ψ ∘ sqMap
  have hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ U_uv :=
    hψ_sm.comp hsqMap_sm.contMDiff.contMDiffOn hsqMap_maps
  have hM_eq : ∀ z ∈ U_uv, H_raw (sqMap z) =
      scaledCornerMat (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2 := by
    intro z hz
    have hzR : sqMap z ∈ R₀ := hsqMap_maps hz
    have h00 := hb00_eq (sqMap z) hzR
    have h01 := hb01_eq (sqMap z) hzR
    have h02 := hb02_eq (sqMap z) hzR
    have h11 := hb11_eq (sqMap z) hzR
    have h12 := hb12_eq (sqMap z) hzR
    have h22 := hb22_eq (sqMap z) hzR
    have hsym : (H_raw (sqMap z))ᵀ = H_raw (sqMap z) := by
      dsimp only [H_raw]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        killingGram_symm, Matrix.mul_assoc]
    have h10 : H_raw (sqMap z) 1 0 = H_raw (sqMap z) 0 1 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 1
    have h20 : H_raw (sqMap z) 2 0 = H_raw (sqMap z) 0 2 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 2
    have h21 : H_raw (sqMap z) 2 1 = H_raw (sqMap z) 1 2 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 1) 2
    ext i j
    match i, j with
    | 0, 0 => exact h00
    | 0, 1 => exact h01
    | 0, 2 => exact h02
    | 1, 0 => rw [h10]; exact h01
    | 1, 1 => exact h11
    | 1, 2 => exact h12
    | 2, 0 => rw [h20]; exact h02
    | 2, 1 => rw [h21]; exact h12
    | 2, 2 => exact h22
  let Din : Plane → ℝ := fun z =>
    scaledCornerInnerDet (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2
  have hDin_sm : ContDiffOn ℝ ∞ Din U_uv :=
    scaledCornerInnerDet_contDiffOn ha00_sm ha01_sm ha02_sm ha11_sm ha12_sm ha22_sm
  have hDin_neg_open : ∀ z ∈ Ioo 0 r_u ×ˢ Ioo 0 ε₀, Din z < 0 := by
    intro z hz
    have hzU : z ∈ U_uv := ⟨⟨by linarith [hz.1.1], hz.1.2⟩, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
    have hreg : σ z ∈ regularExterior S := hψ_reg (z.1 ^ 2) z.2 (pow_pos hz.1.1 2) hz.2
    have hdet_neg : (H_raw (sqMap z)).det < 0 := by
      dsimp only [H_raw]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQ_det, one_mul, mul_one]
      exact (S.regular_orbit_gram (σ z) hreg.1 hreg.2).2
    rw [hM_eq z hzU, scaledCornerMat_det] at hdet_neg
    have hpos : 0 < z.1 ^ 2 * z.2 ^ 2 := mul_pos (pow_pos hz.1.1 2) (pow_pos hz.2.1 2)
    nlinarith
  have hDin_0_le : Din (0, 0) ≤ 0 := by
    have hcont : ContinuousAt Din (0, 0) :=
      (hDin_sm.contDiffAt (hU_uv_open.mem_nhds
        ⟨⟨neg_lt_zero.mpr hr_u_pos, hr_u_pos⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩)).continuousAt
    have hpath : Tendsto (fun t : ℝ => ((t, t) : Plane)) (𝓝[>] 0) (𝓝 (0, 0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    refine le_of_tendsto (hcont.tendsto.comp hpath) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr_u_pos hε₀)] with t ht
    exact (hDin_neg_open (t, t) ⟨⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩,
      ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩⟩).le
  have hDin_0_eq : Din (0, 0) = b00 (0, 0) * b11 (0, 0) * b22 (0, 0) := by
    simp [Din, scaledCornerInnerDet, a00, a11, a22, sqMap]
  have hDin_0_neg : Din (0, 0) < 0 := by
    have hne : Din (0, 0) ≠ 0 := by
      rw [hDin_0_eq]; exact mul_ne_zero (mul_ne_zero hb00_0_ne hb11_0_pos.ne') hb22_0_pos.ne'
    exact lt_of_le_of_ne hDin_0_le hne
  have hb00_0_neg : b00 (0, 0) < 0 := by
    rw [hDin_0_eq] at hDin_0_neg
    nlinarith [mul_pos hb11_0_pos hb22_0_pos]
  -- Smoothness and exact parity of base metric and couplings via `poleCollar_F5_smooth_and_parity`
  obtain ⟨hgF5_sm, hgF5_par⟩ := poleCollar_F5_smooth_and_parity S hψ_sm hψ_refl
  let gF5 : Plane → Fin 5 → Fin 5 → ℝ := fun z i j =>
    S.g.form (ψ z)
      (![S.T (ψ z), S.Φ₁ (ψ z), S.Φ₂ (ψ z), e_ρ z, e_t z] i)
      (![S.T (ψ z), S.Φ₁ (ψ z), S.Φ₂ (ψ z), e_ρ z, e_t z] j)
  let g_ρρ : Plane → ℝ := fun z => gF5 z 3 3
  let g_ρt : Plane → ℝ := fun z => gF5 z 3 4
  let g_tt : Plane → ℝ := fun z => gF5 z 4 4
  let c_ρ : Fin 3 → Plane → ℝ := fun i z => S.g.form (ψ z) (E_H z i) (e_ρ z)
  let c_t : Fin 3 → Plane → ℝ := fun i z => S.g.form (ψ z) (E_H z i) (e_t z)
  have hc_ρ_exp : ∀ z, c_ρ 0 z = gF5 z 0 3 + S.Ω₁ * gF5 z 1 3 + S.Ω₂ * gF5 z 2 3 ∧
      c_ρ 1 z = (v.1 : ℝ) * gF5 z 1 3 + (v.2 : ℝ) * gF5 z 2 3 ∧
      c_ρ 2 z = (w.1 : ℝ) * gF5 z 1 3 + (w.2 : ℝ) * gF5 z 2 3 := fun z => by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [c_ρ, E_H, gF5, S.horizon_generator_eq, map_add, map_smul, smul_eq_mul]
  have hc_t_exp : ∀ z, c_t 0 z = gF5 z 0 4 + S.Ω₁ * gF5 z 1 4 + S.Ω₂ * gF5 z 2 4 ∧
      c_t 1 z = (v.1 : ℝ) * gF5 z 1 4 + (v.2 : ℝ) * gF5 z 2 4 ∧
      c_t 2 z = (w.1 : ℝ) * gF5 z 1 4 + (w.2 : ℝ) * gF5 z 2 4 := fun z => by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [c_t, E_H, gF5, S.horizon_generator_eq, map_add, map_smul, smul_eq_mul]
  have hc_ρ_sm : ∀ i : Fin 3, ContDiffOn ℝ ∞ (c_ρ i) R₀ := fun i => by
    match i with
    | 0 =>
      have heq : c_ρ 0 = fun z => gF5 z 0 3 + S.Ω₁ * gF5 z 1 3 + S.Ω₂ * gF5 z 2 3 :=
        funext fun z => (hc_ρ_exp z).1
      rw [heq]
      exact ((hgF5_sm 0 3).add (contDiffOn_const.mul (hgF5_sm 1 3))).add
        (contDiffOn_const.mul (hgF5_sm 2 3))
    | 1 =>
      have heq : c_ρ 1 = fun z => (v.1 : ℝ) * gF5 z 1 3 + (v.2 : ℝ) * gF5 z 2 3 :=
        funext fun z => (hc_ρ_exp z).2.1
      rw [heq]; exact (contDiffOn_const.mul (hgF5_sm 1 3)).add (contDiffOn_const.mul (hgF5_sm 2 3))
    | 2 =>
      have heq : c_ρ 2 = fun z => (w.1 : ℝ) * gF5 z 1 3 + (w.2 : ℝ) * gF5 z 2 3 :=
        funext fun z => (hc_ρ_exp z).2.2
      rw [heq]; exact (contDiffOn_const.mul (hgF5_sm 1 3)).add (contDiffOn_const.mul (hgF5_sm 2 3))
  have hc_t_sm : ∀ i : Fin 3, ContDiffOn ℝ ∞ (c_t i) R₀ := fun i => by
    match i with
    | 0 =>
      have heq : c_t 0 = fun z => gF5 z 0 4 + S.Ω₁ * gF5 z 1 4 + S.Ω₂ * gF5 z 2 4 :=
        funext fun z => (hc_t_exp z).1
      rw [heq]
      exact ((hgF5_sm 0 4).add (contDiffOn_const.mul (hgF5_sm 1 4))).add
        (contDiffOn_const.mul (hgF5_sm 2 4))
    | 1 =>
      have heq : c_t 1 = fun z => (v.1 : ℝ) * gF5 z 1 4 + (v.2 : ℝ) * gF5 z 2 4 :=
        funext fun z => (hc_t_exp z).2.1
      rw [heq]; exact (contDiffOn_const.mul (hgF5_sm 1 4)).add (contDiffOn_const.mul (hgF5_sm 2 4))
    | 2 =>
      have heq : c_t 2 = fun z => (w.1 : ℝ) * gF5 z 1 4 + (w.2 : ℝ) * gF5 z 2 4 :=
        funext fun z => (hc_t_exp z).2.2
      rw [heq]; exact (contDiffOn_const.mul (hgF5_sm 1 4)).add (contDiffOn_const.mul (hgF5_sm 2 4))
  have hg_ρt_t0 : ∀ ρ ∈ Ioo (-ε₀) ε₀, g_ρt (ρ, 0) = 0 := fun ρ hρ => by
    have h := hgF5_par (ρ, 0) ⟨hρ, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩ 3 4
    change g_ρt (ρ, -0) = (if (3 : Fin 5) = 4 then (-1 : ℝ) else 1) *
      (if (4 : Fin 5) = 4 then (-1 : ℝ) else 1) * g_ρt (ρ, 0) at h
    norm_num at h; linarith
  have hc_ρ1_even : ∀ z ∈ R₀, c_ρ 1 (z.1, -z.2) = c_ρ 1 z := fun z hz => by
    rw [(hc_ρ_exp (z.1, -z.2)).2.1, (hc_ρ_exp z).2.1]
    have h1 := hgF5_par z hz 1 3; have h2 := hgF5_par z hz 2 3
    norm_num at h1 h2
    change gF5 (z.1, -z.2) 1 3 = gF5 z 1 3 at h1
    change gF5 (z.1, -z.2) 2 3 = gF5 z 2 3 at h2
    rw [h1, h2]
  have hc_ρ1_t0 : ∀ ρ ∈ Ioo (-ε₀) ε₀, c_ρ 1 (ρ, 0) = 0 := fun ρ _ => by
    change S.g.form (ψ (ρ, 0)) ((v.1 : ℝ) • S.Φ₁ (ψ (ρ, 0)) + (v.2 : ℝ) • S.Φ₂ (ψ (ρ, 0))) _ = 0
    rw [hV_t0 ρ, map_zero, _root_.zero_apply]
  obtain ⟨hr1, h_hr1_sm, h_hr1_eq, _⟩ := hadamard_div_v_sq hε₀ hε₀ (hc_ρ_sm 1) hc_ρ1_t0
    (fun u hu v' hv' => hc_ρ1_even (u, v') ⟨hu, hv'⟩)
  have hc_t_odd : ∀ i : Fin 3, ∀ z ∈ R₀, c_t i (z.1, -z.2) = -c_t i z := fun i z hz => by
    have h0 := hgF5_par z hz 0 4; have h1 := hgF5_par z hz 1 4; have h2 := hgF5_par z hz 2 4
    norm_num at h0 h1 h2
    change gF5 (z.1, -z.2) 0 4 = -gF5 z 0 4 at h0
    change gF5 (z.1, -z.2) 1 4 = -gF5 z 1 4 at h1
    change gF5 (z.1, -z.2) 2 4 = -gF5 z 2 4 at h2
    match i with
    | 0 => rw [(hc_t_exp (z.1, -z.2)).1, (hc_t_exp z).1, h0, h1, h2]; ring
    | 1 => rw [(hc_t_exp (z.1, -z.2)).2.1, (hc_t_exp z).2.1, h1, h2]; ring
    | 2 => rw [(hc_t_exp (z.1, -z.2)).2.2, (hc_t_exp z).2.2, h1, h2]; ring
  have hc_t_ρ0 : ∀ i : Fin 3, ∀ t ∈ Ioo (-ε₀) ε₀, c_t i (0, t) = 0 := by
    intro i t ht
    have he := he_t0 t ht
    have hψ0 : ψ (0, t) = S.horizonEmb (γ_loc t) := S.sliceCollar_zero (γ_loc t)
    have hcast_form_t : ∀ {p q : S.M} (hpq : p = q)
        (u : TangentSpace 𝓘(ℝ, Coord5) q) (w : TangentSpace 𝓘(ℝ, Coord5) q),
        S.g.form p (hpq.symm ▸ u) (hpq.symm ▸ w) = S.g.form q u w := by
      rintro p _ rfl u w; rfl
    have hcast_form : ∀ (u : TangentSpace 𝓘(ℝ, Coord5) (S.horizonEmb (γ_loc t))),
        S.g.form (ψ (0, t)) (hψ0.symm ▸ u) (e_t (0, t)) =
          S.g.form (S.horizonEmb (γ_loc t)) u
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) t (1 : ℝ)) := fun u => by
      rw [he, hcast_form_t hψ0]
    have hcast_sec : ∀ (X : ∀ p : S.M, TangentSpace 𝓘(ℝ, Coord5) p) {p q : S.M} (hpq : p = q),
        X p = hpq.symm ▸ X q := by
      rintro X p _ rfl; rfl
    match i with
    | 0 =>
      have htan : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) t (1 : ℝ) ∈
          S.horizon.tangent (0, γ_loc t) := by
        have hfun : (S.horizonEmb ∘ γ_loc) = S.horizon.map ∘ fun s => mkHC S 0 (γ_loc s) := by
          funext s
          change S.horizonEmb (γ_loc s) = S.horizon.map (0, γ_loc s)
          rw [S.horizon_map_eq, S.station_zero]
        have hmd_h : MDifferentiableAt 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map
            (mkHC S 0 (γ_loc t)) :=
          S.horizon.embedded.isImmersion.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
        have hmd_c : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3)
            (fun s : ℝ => mkHC S 0 (γ_loc s)) t :=
          ((contMDiffOn_horizonCylinder (S := S) contMDiffOn_const hγ_sm).contMDiffAt
            (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp_apply_model (f := S.horizon.map)
          (g := fun s : ℝ => mkHC S 0 (γ_loc s)) hmd_h hmd_c 1
        refine ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3)
          (fun s : ℝ => mkHC S 0 (γ_loc s)) t (1 : ℝ), ?_⟩
        have hsub : ∀ (g₁ g₂ : ℝ → S.M) (_heq : g₁ = g₂),
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g₁ t (1 : ℝ) : Coord5) =
              mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g₂ t (1 : ℝ) := by
          rintro g₁ _ rfl; rfl
        change (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.horizon.map (mkHC S 0 (γ_loc t))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Vec3) (fun s : ℝ => mkHC S 0 (γ_loc s)) t (1 : ℝ)) : Coord5) = _
        exact hcomp.symm.trans (hsub _ _ hfun.symm)
      have h0_map : S.horizon.map (0, γ_loc t) = S.horizonEmb (γ_loc t) := by
        rw [S.horizon_map_eq, S.station_zero]
      have hnorm0 := (S.horizon.tangent_iff_normal (0, γ_loc t) _).1 htan
      rw [h0_map] at hnorm0
      change S.g.form (ψ (0, t)) (S.horizon.generator (ψ (0, t))) (e_t (0, t)) = 0
      rw [hcast_sec S.horizon.generator hψ0, hcast_form]; exact hnorm0
    | 1 =>
      change S.g.form (ψ (0, t)) ((v.1 : ℝ) • S.Φ₁ (ψ (0, t)) + (v.2 : ℝ) • S.Φ₂ (ψ (0, t))) (e_t (0, t)) = 0
      rw [hcast_sec (fun p => (v.1 : ℝ) • S.Φ₁ p + (v.2 : ℝ) • S.Φ₂ p) hψ0, hcast_form,
        map_add, map_smul, map_smul, _root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, smul_eq_mul, smul_eq_mul, S.g.symmetric,
        S.g.symmetric _ (S.Φ₂ _), hγ_orth₁ t ht, hγ_orth₂ t ht]; ring
    | 2 =>
      change S.g.form (ψ (0, t)) ((w.1 : ℝ) • S.Φ₁ (ψ (0, t)) + (w.2 : ℝ) • S.Φ₂ (ψ (0, t))) (e_t (0, t)) = 0
      rw [hcast_sec (fun p => (w.1 : ℝ) • S.Φ₁ p + (w.2 : ℝ) • S.Φ₂ p) hψ0, hcast_form,
        map_add, map_smul, map_smul, _root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, smul_eq_mul, smul_eq_mul, S.g.symmetric,
        S.g.symmetric _ (S.Φ₂ _), hγ_orth₁ t ht, hγ_orth₂ t ht]; ring
  -- Double Hadamard division `c_t i z = z.1 * z.2 * h_t i z`
  have hct_div : ∀ i : Fin 3, ∃ h : Plane → ℝ,
      ContDiffOn ℝ ∞ h R₀ ∧ ∀ z ∈ R₀, c_t i z = z.1 * z.2 * h z := by
    intro i
    have ⟨hg_sm, hg_eq, _⟩ := hadamard_div_u hε₀ hε₀ (hc_t_sm i) (hc_t_ρ0 i)
    let g_i : Plane → ℝ := fun z => ∫ s in (0 : ℝ)..1, partialP 0 (c_t i) (s * z.1, z.2)
    have hg_t0 : ∀ ρ ∈ Ioo (-ε₀) ε₀, g_i (ρ, 0) = 0 := fun ρ hρ => by
      have hodd_g : g_i (ρ, -0) = -g_i (ρ, 0) := by
        dsimp only [g_i]
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le zero_le_one] at hs
        have hsr : s * ρ ∈ Ioo (-ε₀) ε₀ :=
          ⟨by nlinarith [hρ.1, hρ.2, hs.1, hs.2], by nlinarith [hρ.1, hρ.2, hs.1, hs.2]⟩
        exact partialP_0_neg_v_odd (hc_t_sm i) (hc_t_odd i) (z := (s * ρ, 0))
          ⟨hsr, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩
      simp only [neg_zero] at hodd_g; linarith
    have ⟨hh_sm, hh_eq, _⟩ := hadamard_div_v hε₀ hε₀ hg_sm hg_t0
    refine ⟨fun z => ∫ s in (0 : ℝ)..1, partialP 1 g_i (z.1, s * z.2), hh_sm, fun z hz => ?_⟩
    have h1 := hg_eq z hz
    have h2 := hh_eq z hz
    change c_t i z = z.1 * g_i z at h1
    change g_i z = z.2 * _ at h2
    rw [h1, h2]; ring
  choose ht h_ht_sm h_ht_eq using hct_div
  -- Build smooth candidate orbit-space metric `q_cand` on `U_uv`
  let q_cand : Plane → BaseMat := fun z =>
    !![4 * z.1 ^ 2 * g_ρρ (sqMap z), 2 * z.1 * g_ρt (sqMap z);
       2 * z.1 * g_ρt (sqMap z), g_tt (sqMap z)] -
    poleSchurSub (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z)
      (c_ρ 0 (sqMap z)) (hr1 (sqMap z)) (c_ρ 2 (sqMap z))
      (ht 0 (sqMap z)) (ht 1 (sqMap z)) (ht 2 (sqMap z)) z.1 z.2
  have hq_cand_0 : q_cand (0, 0) 0 0 = -4 * c_ρ 0 (0, 0) ^ 2 / b00 (0, 0) ∧
      q_cand (0, 0) 0 1 = 0 ∧ q_cand (0, 0) 1 0 = 0 ∧ q_cand (0, 0) 1 1 = 1 := by
    have hgtt0 : g_tt (0, 0) = 1 := by
      have he := he_t0 0 ⟨neg_lt_zero.mpr hε₀, hε₀⟩
      have hψ0 : ψ (0, 0) = S.horizonEmb (γ_loc 0) := S.sliceCollar_zero (γ_loc 0)
      change S.g.form (ψ (0, 0)) (e_t (0, 0)) (e_t (0, 0)) = 1
      rw [he]
      have hcast : ∀ {p q : S.M} (hpq : p = q) (u : TangentSpace 𝓘(ℝ, Coord5) q),
          S.g.form p (hpq.symm ▸ u) (hpq.symm ▸ u) = S.g.form q u u := by
        rintro p _ rfl u; rfl
      rw [hcast hψ0]
      exact hγ_unit 0 ⟨neg_lt_zero.mpr hε₀, hε₀⟩
    have hD0 : scaledCornerInnerDet (b00 (0, 0)) (b01 (0, 0)) (b02 (0, 0))
        (b11 (0, 0)) (b12 (0, 0)) (b22 (0, 0)) 0 0 = b00 (0, 0) * b11 (0, 0) * b22 (0, 0) := by
      simp [scaledCornerInnerDet]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [q_cand, poleSchurSub, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, smul_eq_mul, a00, a01, a02, a11, a12, a22, sqMap,
        Function.comp_apply, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, sub_zero,
        add_zero, zero_sub, hD0]
      field_simp [hb00_0_ne, hb11_0_pos.ne', hb22_0_pos.ne']
    · simp [q_cand, poleSchurSub]
    · simp [q_cand, poleSchurSub]
    · simp [q_cand, poleSchurSub, sqMap, hgtt0]
  have hcr0_ne : c_ρ 0 (0, 0) ≠ 0 := by
    change S.g.form (ψ (0, 0)) (S.horizon.generator (ψ (0, 0))) (e_ρ (0, 0)) ≠ 0
    rw [he_ρ0]
    have hψ0 : ψ (0, 0) = S.horizonEmb (γ_loc 0) := S.sliceCollar_zero (γ_loc 0)
    have hcast_g : ∀ {p q : S.M} (_hpq : p = q) (v : Coord5),
        S.g.form p (S.horizon.generator p) v =
          S.g.form q (S.horizon.generator q) v := by
      rintro p _ rfl v; rfl
    exact (hcast_g hψ0 _).symm ▸ S.sliceCollar_transverse (γ_loc 0)
  have hq0_pos00 : 0 < q_cand (0, 0) 0 0 := by
    rw [hq_cand_0.1]
    exact div_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero hcr0_ne]) hb00_0_neg
  have hq0_det : 0 < (q_cand (0, 0)).det := by
    rw [Matrix.det_fin_two, hq_cand_0.2.1, hq_cand_0.2.2.1, hq_cand_0.2.2.2]
    linarith
  -- Choose an open ball `U = Metric.ball (0, 0) r_c ⊆ U_uv` where `Din < 0` and `IsPosDef2 q_cand`
  have hq_cand_sm_on : ∀ V : Set Plane, V ⊆ U_uv → (∀ z ∈ V, Din z ≠ 0) →
      ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z => q_cand z i j) V := by
    intro V hV_sub hV_ne i j
    have hsqV : MapsTo sqMap V R₀ := fun z hz => hsqMap_maps (hV_sub hz)
    have hsubV := poleSchurSub_contDiffOn (ha00_sm.mono hV_sub) (ha01_sm.mono hV_sub)
      (ha02_sm.mono hV_sub) (ha11_sm.mono hV_sub) (ha12_sm.mono hV_sub) (ha22_sm.mono hV_sub)
      ((hc_ρ_sm 0).comp hsqMap_sm.contDiffOn hsqV) (h_hr1_sm.comp hsqMap_sm.contDiffOn hsqV)
      ((hc_ρ_sm 2).comp hsqMap_sm.contDiffOn hsqV) ((h_ht_sm 0).comp hsqMap_sm.contDiffOn hsqV)
      ((h_ht_sm 1).comp hsqMap_sm.contDiffOn hsqV) ((h_ht_sm 2).comp hsqMap_sm.contDiffOn hsqV)
      hV_ne i j
    have h1 := contDiffOn_fst (𝕜 := ℝ) (n := ∞) (s := V)
    have hρρV := (hgF5_sm 3 3).comp hsqMap_sm.contDiffOn hsqV
    have hρtV := (hgF5_sm 3 4).comp hsqMap_sm.contDiffOn hsqV
    have httV := (hgF5_sm 4 4).comp hsqMap_sm.contDiffOn hsqV
    match i, j with
    | 0, 0 => exact ((contDiffOn_const.mul (h1.pow 2)).mul hρρV).sub hsubV
    | 0, 1 => exact ((contDiffOn_const.mul h1).mul hρtV).sub hsubV
    | 1, 0 => exact ((contDiffOn_const.mul h1).mul hρtV).sub hsubV
    | 1, 1 => exact httV.sub hsubV
  have hDin_cont0 : ContinuousAt Din (0, 0) :=
    (hDin_sm.contDiffAt (hU_uv_open.mem_nhds
      ⟨⟨neg_lt_zero.mpr hr_u_pos, hr_u_pos⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩)).continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_uv_open (0, 0)
    ⟨⟨neg_lt_zero.mpr hr_u_pos, hr_u_pos⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩
  have hDin_ev : ∀ᶠ z in 𝓝 ((0, 0) : Plane), Din z < 0 :=
    hDin_cont0.eventually (Iio_mem_nhds hDin_0_neg)
  obtain ⟨r₂, hr₂_pos, hr₂_Din⟩ := Metric.eventually_nhds_iff.mp hDin_ev
  let V₁ : Set Plane := Metric.ball (0, 0) (min r₁ r₂)
  have hV₁_open : IsOpen V₁ := Metric.isOpen_ball
  have hV₁_sub : V₁ ⊆ U_uv := fun z hz => hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hV₁_Din : ∀ z ∈ V₁, Din z < 0 := fun z hz =>
    hr₂_Din (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))
  have hq_V₁_sm : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z => q_cand z i j) V₁ :=
    hq_cand_sm_on V₁ hV₁_sub (fun z hz => (hV₁_Din z hz).ne)
  have h0_V₁ : ((0, 0) : Plane) ∈ V₁ := Metric.mem_ball_self (lt_min hr₁_pos hr₂_pos)
  have hq00_cont0 : ContinuousAt (fun z => q_cand z 0 0) (0, 0) :=
    (hq_V₁_sm 0 0).continuousOn.continuousAt (hV₁_open.mem_nhds h0_V₁)
  have hqdet_cont0 : ContinuousAt (fun z => (q_cand z).det) (0, 0) := by
    have heq : (fun z => (q_cand z).det) =
        fun z => q_cand z 0 0 * q_cand z 1 1 - q_cand z 0 1 * q_cand z 1 0 := by
      funext z; rw [Matrix.det_fin_two]
    rw [heq]
    exact (((hq_V₁_sm 0 0).continuousOn.continuousAt (hV₁_open.mem_nhds h0_V₁)).mul
      ((hq_V₁_sm 1 1).continuousOn.continuousAt (hV₁_open.mem_nhds h0_V₁))).sub
      (((hq_V₁_sm 0 1).continuousOn.continuousAt (hV₁_open.mem_nhds h0_V₁)).mul
      ((hq_V₁_sm 1 0).continuousOn.continuousAt (hV₁_open.mem_nhds h0_V₁)))
  have hpos_ev : ∀ᶠ z in 𝓝 ((0, 0) : Plane), 0 < q_cand z 0 0 ∧ 0 < (q_cand z).det :=
    (hq00_cont0.eventually (Ioi_mem_nhds hq0_pos00)).and
      (hqdet_cont0.eventually (Ioi_mem_nhds hq0_det))
  obtain ⟨r₃, hr₃_pos, hr₃_posDef⟩ := Metric.eventually_nhds_iff.mp hpos_ev
  let r_c : ℝ := min (min r₁ r₂) r₃
  have hr_c_pos : 0 < r_c := lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos
  let U : Set Plane := Metric.ball (0, 0) r_c
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_sub_V₁ : U ⊆ V₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hU_sub : U ⊆ U_uv := fun z hz => hV₁_sub (hU_sub_V₁ hz)
  have hU_Din : ∀ z ∈ U, Din z < 0 := fun z hz => hV₁_Din z (hU_sub_V₁ hz)
  have hU_q_pos : ∀ z ∈ U, IsPosDef2 (q_cand z) := fun z hz => by
    have hpd := hr₃_posDef (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))
    refine ⟨?_, hpd.1, hpd.2⟩
    ext a b; fin_cases a <;> fin_cases b <;> simp [q_cand, poleSchurSub]
  let δ : ℝ := r_c / 3
  have hδ_pos : 0 < δ := by positivity
  have hbox_sub : Icc 0 δ ×ˢ Icc 0 δ ⊆ U := fun z hz => by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1]
    exact lt_of_le_of_lt (max_le hz.1.2 hz.2.2) (by dsimp [δ]; linarith)
  let O : Set Plane := Ioo 0 δ ×ˢ Ioo 0 δ
  have hO_sub_U : O ⊆ U := fun z hz => hbox_sub ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hO_sub_uv : O ⊆ U_uv := fun z hz => hU_sub (hO_sub_U hz)
  have hO_open : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hO_conn : IsConnected O := (isConnected_Ioo hδ_pos).prod (isConnected_Ioo hδ_pos)
  -- Show `sectionSchurMetric S σ z = q_cand z` on `O`
  have hσ_reg : ∀ z ∈ O, σ z ∈ regularExterior S := fun z hz =>
    hψ_reg (z.1 ^ 2) z.2 (pow_pos hz.1.1 2) ⟨hz.2.1, (hO_sub_uv hz).2.2⟩
  have hschur_eq : ∀ z ∈ O, sectionSchurMetric S σ z = q_cand z := by
    intro z hz
    have hzU := hO_sub_U hz
    have hz_uv := hO_sub_uv hz
    have hzR := hsqMap_maps hz_uv
    have hmd_ψ : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ (sqMap z) :=
      (hψ_sm.contMDiffAt (hR₀_open.mem_nhds hzR)).mdifferentiableAt (by simp)
    have hmd_sq : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) sqMap z :=
      hsqMap_sm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hd_sq : ∀ a : Fin 2,
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) sqMap z (dir a) =
          if a = 0 then (2 * z.1) • ((1, 0) : Plane) else (0, 1) := by
      intro a
      have hfd : HasFDerivAt sqMap
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (2 * z.1, (0 : ℝ)) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((0 : ℝ), (1 : ℝ))) z := by
        have h1 : HasFDerivAt (fun w : Plane => w.1 ^ 2)
            ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
          have h := (hasDerivAt_pow 2 z.1).comp_hasFDerivAt z
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
          rw [show ((2 : ℕ) : ℝ) * z.1 ^ (2 - 1) = 2 * z.1 by norm_num] at h
          exact h
        have h2 : HasFDerivAt (fun w : Plane => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        convert h1.prodMk h2 using 1
        apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; ext
        · simp [mul_comm]
        · simp
      rw [mfderiv_eq_fderiv_apply, hfd.fderiv]
      match a with
      | 0 => simp [dir]; rfl
      | 1 => simp [dir]; rfl
    have hdσ0 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir 0) = (2 * z.1) • e_ρ (sqMap z) := by
      change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (ψ ∘ sqMap) z (dir 0) = _
      rw [mfderiv_comp_apply_model hmd_ψ hmd_sq (dir 0), hd_sq 0]
      simp only [ite_true]
      exact ContinuousLinearMap.map_smul (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ψ (sqMap z))
        (2 * z.1) ((1, 0) : Plane)
    have hdσ1 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir 1) = e_t (sqMap z) := by
      change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (ψ ∘ sqMap) z (dir 1) = _
      rw [mfderiv_comp_apply_model hmd_ψ hmd_sq (dir 1), hd_sq 1]
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false]; rfl
    -- Compare base Gram and Schur subtraction in `sectionSchurMetric` vs `q_cand`
    unfold sectionSchurMetric
    set G_raw : Mat := S.killingGram (σ z)
    set C_raw : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i α =>
      S.g.form (σ z) (![S.T (σ z), S.Φ₁ (σ z), S.Φ₂ (σ z)] i)
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α))
    have hbase_eq : Matrix.of (fun α β : Fin 2 =>
        S.g.form (σ z) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir β))) =
        !![4 * z.1 ^ 2 * g_ρρ (sqMap z), 2 * z.1 * g_ρt (sqMap z);
           2 * z.1 * g_ρt (sqMap z), g_tt (sqMap z)] := by
      ext α β
      match α, β with
      | 0, 0 =>
        simp only [Matrix.of_apply, hdσ0, map_smul, _root_.smul_apply, smul_eq_mul]
        change 2 * z.1 * (2 * z.1 * g_ρρ (sqMap z)) = 4 * z.1 ^ 2 * g_ρρ (sqMap z); ring
      | 0, 1 =>
        simp only [Matrix.of_apply, hdσ0, hdσ1, map_smul, _root_.smul_apply, smul_eq_mul]; rfl
      | 1, 0 =>
        simp only [Matrix.of_apply, hdσ0, hdσ1, map_smul, smul_eq_mul]
        rw [S.g.symmetric]; rfl
      | 1, 1 =>
        simp only [Matrix.of_apply, hdσ1]; rfl
    have hC_Q : Qᵀ * C_raw =
        !![2 * z.1 * c_ρ 0 (sqMap z), z.1 ^ 2 * z.2 * ht 0 (sqMap z);
           2 * z.1 * z.2 ^ 2 * hr1 (sqMap z), z.1 ^ 2 * z.2 * ht 1 (sqMap z);
           2 * z.1 * c_ρ 2 (sqMap z), z.1 ^ 2 * z.2 * ht 2 (sqMap z)] := by
      have hKE : ∀ a : Fin 3, ∑ k : Fin 3,
          Q k a • (![S.T (σ z), S.Φ₁ (σ z), S.Φ₂ (σ z)] : Fin 3 → _) k = E_H (sqMap z) a := fun a => by
        match a with
        | 0 => simp [Fin.sum_univ_three, Q, horizonBasisMat, E_H, σ, S.horizon_generator_eq, add_assoc]
        | 1 => simp [Fin.sum_univ_three, Q, horizonBasisMat, E_H, σ]
        | 2 => simp [Fin.sum_univ_three, Q, horizonBasisMat, E_H, σ]
      have hent : ∀ i : Fin 3, ∀ α : Fin 2,
          (Qᵀ * C_raw) i α = S.g.form (ψ (sqMap z)) (E_H (sqMap z) i)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α)) := fun i α => by
        rw [← hKE i]
        simp only [C_raw, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_three, map_add, map_smul, _root_.add_apply,
          _root_.smul_apply, smul_eq_mul, σ, Function.comp_apply]
      ext i α
      rw [hent i α]
      match i, α with
      | 0, 0 =>
        rw [hdσ0, map_smul, smul_eq_mul]; rfl
      | 0, 1 =>
        rw [hdσ1]
        dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact h_ht_eq 0 (sqMap z) hzR
      | 1, 0 =>
        rw [hdσ0, map_smul, smul_eq_mul]
        dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 := h_hr1_eq (sqMap z) hzR
        change c_ρ 1 (sqMap z) = z.2 ^ 2 * hr1 (sqMap z) at h1
        change 2 * z.1 * c_ρ 1 (sqMap z) = 2 * z.1 * z.2 ^ 2 * hr1 (sqMap z)
        rw [h1]; ring
      | 1, 1 =>
        rw [hdσ1]
        dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact h_ht_eq 1 (sqMap z) hzR
      | 2, 0 =>
        rw [hdσ0, map_smul, smul_eq_mul]; rfl
      | 2, 1 =>
        rw [hdσ1]
        dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact h_ht_eq 2 (sqMap z) hzR
    have hreg := hσ_reg z hz
    have hG_unit : IsUnit G_raw.det := isUnit_iff_ne_zero.mpr (S.regular_orbit_gram (σ z) hreg.1 hreg.2).2.ne
    have hH_inv : (H_raw (sqMap z))⁻¹ = Q⁻¹ * G_raw⁻¹ * (Qᵀ)⁻¹ := by
      have hQt_unit : IsUnit Qᵀ.det := by rw [Matrix.det_transpose]; exact hQ_unit
      have hprod : (Q⁻¹ * G_raw⁻¹ * (Qᵀ)⁻¹) * (Qᵀ * G_raw * Q) = 1 := by
        calc (Q⁻¹ * G_raw⁻¹ * (Qᵀ)⁻¹) * (Qᵀ * G_raw * Q)
            = Q⁻¹ * G_raw⁻¹ * ((Qᵀ)⁻¹ * Qᵀ) * G_raw * Q := by simp only [Matrix.mul_assoc]
          _ = Q⁻¹ * (G_raw⁻¹ * G_raw) * Q := by
              rw [Matrix.nonsing_inv_mul _ hQt_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q⁻¹ * Q := by rw [Matrix.nonsing_inv_mul _ hG_unit, Matrix.mul_one]
          _ = 1 := hQ_inv_mul
      have hH_unit : IsUnit (H_raw (sqMap z)).det := by
        dsimp only [H_raw]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQ_det,
          one_mul, mul_one]; exact hG_unit
      have h1 := congrArg (· * (H_raw (sqMap z))⁻¹) hprod
      rw [Matrix.mul_assoc] at h1
      change (Q⁻¹ * G_raw⁻¹ * (Qᵀ)⁻¹) * (H_raw (sqMap z) * (H_raw (sqMap z))⁻¹) =
        1 * (H_raw (sqMap z))⁻¹ at h1
      rw [Matrix.mul_nonsing_inv _ hH_unit, Matrix.mul_one, Matrix.one_mul] at h1
      exact h1.symm
    have hschur_conj : C_rawᵀ * G_raw⁻¹ * C_raw = (Qᵀ * C_raw)ᵀ * (H_raw (sqMap z))⁻¹ * (Qᵀ * C_raw) := by
      rw [hH_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hQt_unit : IsUnit Qᵀ.det := by rw [Matrix.det_transpose]; exact hQ_unit
      calc C_rawᵀ * G_raw⁻¹ * C_raw
          = C_rawᵀ * (Q * Q⁻¹) * G_raw⁻¹ * ((Qᵀ)⁻¹ * Qᵀ) * C_raw := by
              rw [hQ_mul_inv, Matrix.nonsing_inv_mul _ hQt_unit, Matrix.mul_one, Matrix.mul_one]
        _ = C_rawᵀ * Q * (Q⁻¹ * G_raw⁻¹ * (Qᵀ)⁻¹) * (Qᵀ * C_raw) := by
              simp only [Matrix.mul_assoc]
    dsimp only
    rw [hbase_eq, hschur_conj, hC_Q, hM_eq z hz_uv]
    dsimp only [q_cand]
    rw [poleSchurSub_eq_matrix_prod _ _ _ _ _ _ _ _ _ _ _ _ z.1 z.2 hz.1.1.ne' hz.2.1.ne'
      (hU_Din z hzU).ne]
  -- Apply `hodge_pullback_general` on `O`
  have hq_pos_O : ∀ z ∈ O, IsPosDef2 (sectionSchurMetric S σ z) := fun z hz => by
    rw [hschur_eq z hz]; exact hU_q_pos z (hO_sub_U hz)
  have hq_cont_O : ∀ a b : Fin 2, ContinuousOn (fun z => sectionSchurMetric S σ z a b) O := by
    intro a b
    exact ((hq_V₁_sm a b).continuousOn.mono (fun z hz => hU_sub_V₁ (hO_sub_U hz))).congr
      fun z hz => congr_fun (congr_fun (hschur_eq z hz) a) b
  obtain ⟨_, sgn, hsgn, hhodge_raw⟩ := hodge_pullback_general S c1 c2 hO_open hO_conn
    (hσ_sm.mono hO_sub_uv) hσ_reg hq_pos_O hq_cont_O
  -- Verify `y` formula and `w.g` formula on `O`
  have hy_eq : ∀ z ∈ O, (c2.orbitMap (σ z)).1 = 2 * z.1 * z.2 * Real.sqrt (-Din z) := by
    intro z hz
    have hz_uv := hO_sub_uv hz
    have harea := orbitMap_y_eq_doubledArea S c1 c2 (hσ_reg z hz)
    have hdet : (S.killingGram (σ z)).det = z.1 ^ 2 * z.2 ^ 2 * Din z := by
      have h1 : (H_raw (sqMap z)).det = (S.killingGram (σ z)).det := by
        dsimp only [H_raw]
        simp only [Matrix.det_mul, Matrix.det_transpose, hQ_det, one_mul, mul_one]; rfl
      rw [← h1, hM_eq z hz_uv, scaledCornerMat_det]
    rw [harea, hdet]
    have hsq : -(z.1 ^ 2 * z.2 ^ 2 * Din z) = (z.1 * z.2) ^ 2 * (-Din z) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hz.1.1.le hz.2.1.le)]
    ring
  have hhodge_O : ∀ z ∈ O, ∀ a : Fin 2,
      partialP a (fun w => (c2.orbitMap (σ w)).2) z =
        sgn * hodgeStar q_cand (fun z' => 2 * z'.1 * z'.2 * Real.sqrt (-Din z')) z a := by
    intro z hz a
    have h1 := hhodge_raw z hz a
    have hev_y : (fun w => (c2.orbitMap (σ w)).1) =ᶠ[𝓝 z]
        fun z' => 2 * z'.1 * z'.2 * Real.sqrt (-Din z') :=
      Filter.mem_of_superset (hO_open.mem_nhds hz) hy_eq
    have hfd_y : ∀ b : Fin 2, partialP b (fun w => (c2.orbitMap (σ w)).1) z =
        partialP b (fun z' => 2 * z'.1 * z'.2 * Real.sqrt (-Din z')) z := fun b => by
      change (fderiv ℝ _ z) (dir b) = (fderiv ℝ _ z) (dir b)
      rw [hev_y.fderiv_eq]
    rw [h1]
    congr 1
    fin_cases a <;> simp [hodgeStar, hschur_eq z hz, hfd_y 0, hfd_y 1]
  have hgram_O : ∀ z ∈ O, c2.w.g (c2.orbitMap (σ z)) =
      Pᵀ * scaledCornerMat (a00 z) (a01 z) (a02 z) (a11 z) (a12 z) (a22 z) z.1 z.2 * P := by
    intro z hz
    rw [c2.gram_pullback (σ z) (hσ_reg z hz).1, ← hM_eq z (hO_sub_uv hz)]
    have hQt_inv : (Q⁻¹)ᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQ_mul_inv, Matrix.transpose_one]
    dsimp only [P, H_raw]
    rw [Matrix.transpose_mul]
    calc (killingBasisMatrix 1 c2.basis)ᵀ * S.killingGram (σ z) * killingBasisMatrix 1 c2.basis
        = (killingBasisMatrix 1 c2.basis)ᵀ * (1 * S.killingGram (σ z) * 1) *
            killingBasisMatrix 1 c2.basis := by simp
      _ = (killingBasisMatrix 1 c2.basis)ᵀ * (((Q⁻¹)ᵀ * Qᵀ) * S.killingGram (σ z) * (Q * Q⁻¹)) *
            killingBasisMatrix 1 c2.basis := by rw [hQt_inv, hQ_mul_inv]
      _ = (killingBasisMatrix 1 c2.basis)ᵀ * (Q⁻¹)ᵀ * (Qᵀ * S.killingGram (σ z) * Q) *
            (Q⁻¹ * killingBasisMatrix 1 c2.basis) := by simp only [Matrix.mul_assoc]
  -- Diagonal limit `(c2.orbitMap (σ (ε, ε))).2 → x0` as `ε → 0⁺`
  have hlim_diag : Tendsto (fun ε : ℝ => (c2.orbitMap (σ (ε, ε))).2) (𝓝[>] 0) (𝓝 x0) := by
    have hσ_tend : Tendsto (fun ε : ℝ => σ (ε, ε)) (𝓝[>] 0)
        (nhdsWithin (S.horizonEmb (γ_loc 0)) S.exterior) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : ContinuousAt (fun ε : ℝ => σ (ε, ε)) 0 := by
          have hσ0 := (hσ_sm.contMDiffAt (hU_uv_open.mem_nhds
            (⟨⟨neg_lt_zero.mpr hr_u_pos, hr_u_pos⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩ : ((0, 0) : Plane) ∈ U_uv))).continuousAt
          exact ContinuousAt.comp (g := σ) (f := fun ε : ℝ => (ε, ε))
            hσ0 (continuousAt_id.prodMk continuousAt_id)
        have h0 : σ (0, 0) = S.horizonEmb (γ_loc 0) := by
          simp [σ, ψ, sqMap, S.sliceCollar_zero]
        rw [← h0]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact S.sliceCollar_pos_mem_exterior (ε ^ 2) (γ_loc ε) (pow_pos hε 2)
    exact continuous_snd.continuousAt.tendsto.comp (hlim.comp hσ_tend)
  -- Package into `CornerSliceModel c2.w x0`
  have hq01_u0 : ∀ v' ∈ Icc 0 δ, q_cand (0, v') 0 1 = 0 := fun v' _ => by
    simp [q_cand, poleSchurSub]
  have hq01_v0 : ∀ u' ∈ Icc 0 δ, q_cand (u', 0) 0 1 = 0 := fun u' hu' => by
    have hu_uv : (u', (0 : ℝ)) ∈ U_uv := hU_sub (hbox_sub ⟨hu', ⟨le_rfl, hδ_pos.le⟩⟩)
    have hρ_R : u' ^ 2 ∈ Ioo (-ε₀) ε₀ := (hsqMap_maps hu_uv).1
    simp [q_cand, poleSchurSub, sqMap, hg_ρt_t0 (u' ^ 2) hρ_R]
  obtain ⟨C, hCP, ha00C, ha01C, ha02C, ha11C, ha12C, ha22C⟩ :=
    buildPoleCornerSliceModel S c1 c2 hδ_pos hU_open hbox_sub hP_det
      (ha00_sm.mono hU_sub) (ha01_sm.mono hU_sub) (ha02_sm.mono hU_sub)
      (ha11_sm.mono hU_sub) (ha12_sm.mono hU_sub) (ha22_sm.mono hU_sub)
      hU_Din (fun i j => (hq_V₁_sm i j).mono hU_sub_V₁) hU_q_pos hq01_u0 hq01_v0
      sgn hsgn hσ_reg (hσ_sm.mono hO_sub_uv) hy_eq hhodge_O hgram_O hlim_diag
  refine ⟨C, ?_⟩
  have hM00 : C.M (0, 0) = H_raw (0, 0) := by
    have h0U : ((0, 0) : Plane) ∈ U_uv :=
      ⟨⟨neg_lt_zero.mpr hr_u_pos, hr_u_pos⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩
    have h := hM_eq (0, 0) h0U
    simp only [sqMap, zero_pow (by norm_num : 2 ≠ 0)] at h
    rw [h]
    simp [CornerSliceModel.M, ha00C, ha01C, ha02C, ha11C, ha12C, ha22C]
  rw [hM00, hCP]
  have hQt_inv : (Q⁻¹)ᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQ_mul_inv, Matrix.transpose_one]
  have hψ0 : ψ (0, 0) = S.horizonEmb (γ_loc 0) := S.sliceCollar_zero (γ_loc 0)
  dsimp only [P, H_raw]
  rw [hψ0, Matrix.transpose_mul]
  calc (killingBasisMatrix 1 c2.basis)ᵀ * (Q⁻¹)ᵀ *
          (Qᵀ * S.killingGram (S.horizonEmb (γ_loc 0)) * Q) *
          (Q⁻¹ * killingBasisMatrix 1 c2.basis)
      = (killingBasisMatrix 1 c2.basis)ᵀ * (((Q⁻¹)ᵀ * Qᵀ) *
          S.killingGram (S.horizonEmb (γ_loc 0)) * (Q * Q⁻¹)) *
          killingBasisMatrix 1 c2.basis := by simp only [Matrix.mul_assoc]
    _ = (killingBasisMatrix 1 c2.basis)ᵀ * S.killingGram (S.horizonEmb (γ_loc 0)) *
          killingBasisMatrix 1 c2.basis := by rw [hQt_inv, hQ_mul_inv, Matrix.one_mul, Matrix.mul_one]

/-! ## 6. Instantiating Both Horizon Poles & Discharging `nondeg_segment` and `nondeg_currentBound` -/

private theorem horizonPole_model_at_left_meridian (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) (hκ : 0 < S.κ)
    (x0 : ℝ)
    (hlim : Tendsto c2.orbitMap (nhdsWithin (S.horizonEmb (c1.horizonMeridian.γ 0)) S.exterior)
      (nhds (0, x0))) :
    ∃ C : CornerSliceModel c2.w x0, C.Pᵀ * C.M (0, 0) * C.P = c2.w.g (0, x0) := by
  let hm := c1.horizonMeridian
  let ε₀ : ℝ := min hm.ε hm.L_H
  have hε₀ : 0 < ε₀ := lt_min hm.ε_pos hm.L_H_pos
  have hsub : Ioo (-ε₀) ε₀ ⊆ Ioo (-hm.ε) (hm.L_H + hm.ε) := fun t ht =>
    ⟨by linarith [ht.1, min_le_left hm.ε hm.L_H],
     by linarith [ht.2, min_le_right hm.ε hm.L_H, hm.ε_pos]⟩
  have hs0 : hm.s (hm.γ 0) = 0 := hm.s_γ 0 ⟨le_rfl, hm.L_H_pos.le⟩
  obtain ⟨C, hC⟩ := horizonPole_cornerSliceModel S c1 c2 hκ c1.vL_hor c1.vL_hor_prim
    hm.γ ε₀ hε₀ (hm.γ_smooth.mono hsub) (hm.s_pole_left (hm.γ 0) hs0)
    (fun t ht => by
      have ht_Icc : t ∈ Icc 0 hm.L_H := ⟨ht.1.le, le_trans ht.2.le (min_le_right _ _)⟩
      have hst : hm.s (hm.γ t) ∈ Ioo 0 hm.L_H := by
        rw [hm.s_γ t ht_Icc]; exact ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
      exact hm.s_open_regular (hm.γ t) hst)
    (fun t ht => hm.γ_orth₁ t (hsub ht))
    (fun t ht => hm.γ_orth₂ t (hsub ht))
    (fun t ht => hm.γ_unit_speed t (hsub ht))
    (fun t ht => hm.γ_reflect_left t (lt_of_lt_of_le ht (min_le_left _ _)))
    x0 hlim
  refine ⟨C, hC.trans (c2.gram_pullback_horizon_poles hκ (hm.γ 0) x0 (Or.inl hs0) hlim).symm⟩

private theorem horizonPole_model_at_right_meridian (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) (hκ : 0 < S.κ)
    (x0 : ℝ)
    (hlim : Tendsto c2.orbitMap
      (nhdsWithin (S.horizonEmb (c1.horizonMeridian.γ c1.horizonMeridian.L_H)) S.exterior)
      (nhds (0, x0))) :
    ∃ C : CornerSliceModel c2.w x0, C.Pᵀ * C.M (0, 0) * C.P = c2.w.g (0, x0) := by
  let hm := c1.horizonMeridian
  let ε₀ : ℝ := min hm.ε hm.L_H
  have hε₀ : 0 < ε₀ := lt_min hm.ε_pos hm.L_H_pos
  let γ_loc : ℝ → S.H := fun t => hm.γ (hm.L_H - t)
  have hmaps : MapsTo (fun t : ℝ => hm.L_H - t) (Ioo (-ε₀) ε₀) (Ioo (-hm.ε) (hm.L_H + hm.ε)) :=
    fun t ht => ⟨by linarith [ht.2, min_le_right hm.ε hm.L_H, hm.ε_pos],
      by linarith [ht.1, min_le_left hm.ε hm.L_H]⟩
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ_loc (Ioo (-ε₀) ε₀) :=
    hm.γ_smooth.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmaps
  have hsL : hm.s (γ_loc 0) = hm.L_H := by
    dsimp only [γ_loc]; rw [sub_zero]; exact hm.s_γ hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩
  have hd_loc : ∀ t ∈ Ioo (-ε₀) ε₀,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ_loc) t (1 : ℝ) =
        -(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) (hm.L_H - t) (1 : ℝ)) := by
    intro t ht
    have hcomp_eq : (S.horizonEmb ∘ γ_loc) = (S.horizonEmb ∘ hm.γ) ∘ (fun s : ℝ => hm.L_H - s) := rfl
    have hα_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (S.horizonEmb ∘ hm.γ) (Ioo (-hm.ε) (hm.L_H + hm.ε)) := by
      have heq : (S.horizonEmb ∘ hm.γ) = fun s => S.sliceCollar.map (0, hm.γ s) := by
        funext s; exact (S.sliceCollar_zero (hm.γ s)).symm
      rw [heq]
      exact S.sliceCollar.embedded.isImmersion.contMDiff.comp_contMDiffOn
        (contMDiffOn_horizonCylinder (S := S) contMDiffOn_const hm.γ_smooth)
    have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ hm.γ) (hm.L_H - t) :=
      (hα_sm.contMDiffAt (isOpen_Ioo.mem_nhds (hmaps ht))).mdifferentiableAt (by simp)
    have hhd : HasDerivAt (fun s : ℝ => hm.L_H - s) (-1 : ℝ) t :=
      (hasDerivAt_id t).const_sub hm.L_H
    have hd_sub : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => hm.L_H - s) t (1 : ℝ) = (-1 : ℝ) := by
      rw [mfderiv_eq_fderiv_apply, hhd.hasFDerivAt.fderiv]; simp; rfl
    rw [hcomp_eq, mfderiv_comp_apply_model (f := S.horizonEmb ∘ hm.γ)
      (g := fun s : ℝ => hm.L_H - s) hmd1 hhd.differentiableAt.mdifferentiableAt 1, hd_sub]
    exact ContinuousLinearMap.map_neg _ (1 : ℝ)
  have hlim' : Tendsto c2.orbitMap (nhdsWithin (S.horizonEmb (γ_loc 0)) S.exterior) (nhds (0, x0)) := by
    simpa [γ_loc] using hlim
  obtain ⟨C, hC⟩ := horizonPole_cornerSliceModel S c1 c2 hκ c1.vR_hor c1.vR_hor_prim
    γ_loc ε₀ hε₀ hγ_sm (hm.s_pole_right (γ_loc 0) hsL)
    (fun t ht => by
      have ht_Icc : hm.L_H - t ∈ Icc 0 hm.L_H :=
        ⟨by linarith [ht.2, min_le_right hm.ε hm.L_H], by linarith [ht.1]⟩
      have hst : hm.s (γ_loc t) ∈ Ioo 0 hm.L_H := by
        dsimp only [γ_loc]; rw [hm.s_γ (hm.L_H - t) ht_Icc]
        exact ⟨by linarith [ht.2, min_le_right hm.ε hm.L_H], by linarith [ht.1]⟩
      exact hm.s_open_regular (γ_loc t) hst)
    (fun t ht => by
      rw [hd_loc t ht, map_neg, _root_.neg_apply, hm.γ_orth₁ (hm.L_H - t) (hmaps ht), neg_zero])
    (fun t ht => by
      rw [hd_loc t ht, map_neg, _root_.neg_apply, hm.γ_orth₂ (hm.L_H - t) (hmaps ht), neg_zero])
    (fun t ht => by
      rw [hd_loc t ht, map_neg, map_neg, _root_.neg_apply, neg_neg,
        hm.γ_unit_speed (hm.L_H - t) (hmaps ht)])
    (fun t ht => by
      have h := hm.γ_reflect_right (-t) (by simpa [abs_neg] using lt_of_lt_of_le ht (min_le_left _ _))
      simpa [γ_loc, sub_eq_add_neg] using h)
    x0 hlim'
  have hgp := c2.gram_pullback_horizon_poles hκ (γ_loc 0) x0 (Or.inr hsL) hlim'
  exact ⟨C, hC.trans hgp.symm⟩

private theorem horizonPole_model_at_end (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) (hκ : 0 < S.κ) (d : End) :
    ∃ C : CornerSliceModel c2.w (d.height c2.e.h c2.e.h),
      C.Pᵀ * C.M (0, 0) * C.P = c2.w.g (0, d.height c2.e.h c2.e.h) := by
  let hm := c1.horizonMeridian
  have hs0 : hm.s (hm.γ 0) = 0 := hm.s_γ 0 ⟨le_rfl, hm.L_H_pos.le⟩
  have hsL : hm.s (hm.γ hm.L_H) = hm.L_H := hm.s_γ hm.L_H ⟨hm.L_H_pos.le, le_rfl⟩
  have hleft_eq : End.height .left c2.e.h c2.e.h = 0 := by simp [End.height]
  have hright_eq : End.height .right c2.e.h c2.e.h = c2.e.h := by simp [End.height]
  rcases c2.horizon_poles with ⟨hL0, hRh, _, _⟩ | ⟨hLh, hR0, _, _⟩
  · cases d
    · rw [hleft_eq]; exact horizonPole_model_at_left_meridian S c1 c2 hκ 0 (hL0 (hm.γ 0) hs0)
    · rw [hright_eq]
      exact horizonPole_model_at_right_meridian S c1 c2 hκ c2.e.h (hRh (hm.γ hm.L_H) hsL)
  · cases d
    · rw [hleft_eq]
      exact horizonPole_model_at_right_meridian S c1 c2 hκ 0 (hR0 (hm.γ hm.L_H) hsL)
    · rw [hright_eq]; exact horizonPole_model_at_left_meridian S c1 c2 hκ c2.e.h (hLh (hm.γ 0) hs0)

/-- Axis continuity of `z ↦ c2.w.g (0, z)` at both horizon endpoints `0` and `c2.e.h` when
`0 < S.κ` (`InfinityAndCornersData.nondeg_segment`). -/
theorem nondeg_segment_of_data (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) (hκ : 0 < S.κ) :
    ∀ d : End, ContinuousAt (fun z => c2.w.g (0, z)) (d.height c2.e.h c2.e.h) := by
  intro d
  set x0 : ℝ := d.height c2.e.h c2.e.h
  obtain ⟨C, hC_g0⟩ := horizonPole_model_at_end S c1 c2 hκ d
  have hopen_cont : ∃ ρ > 0, ∀ z : ℝ, z ≠ x0 → |z - x0| < ρ → ContinuousAt c2.w.g (0, z) := by
    by_cases hne : (c2.e.endpoints.erase x0).Nonempty
    · let ρ := (c2.e.endpoints.erase x0).inf' hne (fun s => |s - x0|)
      have hρ_pos : 0 < ρ := by
        rw [Finset.lt_inf'_iff]
        intro s hs
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs))
      refine ⟨ρ, hρ_pos, fun z hz_ne hz_lt => ?_⟩
      have hnot : z ∉ c2.e.endpoints := by
        intro hmem
        have hle : ρ ≤ |z - x0| := Finset.inf'_le (fun s => |s - x0|)
          (Finset.mem_erase.mpr ⟨hz_ne, hmem⟩)
        linarith
      exact (WeylMap.simpleKernel_of_rodFactorization (c2.openRods z hnot)).continuous
    · refine ⟨1, one_pos, fun z hz_ne _ => ?_⟩
      have hnot : z ∉ c2.e.endpoints := fun hmem =>
        hne ⟨z, Finset.mem_erase.mpr ⟨hz_ne, hmem⟩⟩
      exact (WeylMap.simpleKernel_of_rodFactorization (c2.openRods z hnot)).continuous
  exact C.axis_continuousAt_of_open_cont hC_g0.symm hopen_cont

/-- Global compact-box logarithmic current bounds for `0 < S.κ`
(`InfinityAndCornersData.nondeg_currentBound`). -/
theorem nondeg_currentBound_of_data (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) (hκ : 0 < S.κ) :
    ∀ C_bd : ℝ, ∃ M : ℝ, ∀ p : Plane,
      0 ≤ p.1 → p.1 ≤ C_bd → |p.2| ≤ C_bd → ‖c2.w.U p‖ ≤ M ∧ ‖c2.w.V p‖ ≤ M := by
  intro C_bd
  let K : Set Plane := Icc 0 C_bd ×ˢ Icc (-C_bd) C_bd
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_nonneg : ∀ p ∈ K, 0 ≤ p.1 := fun _ hp => hp.1.1
  have hgram : ∀ q : Plane, 0 < q.1 → HasFDerivAt c2.w.g
      (jet (q.1⁻¹ • (c2.w.U q * c2.w.g q)) (q.1⁻¹ • (c2.w.V q * c2.w.g q))) q := fun q hq =>
    c2.chart.gram q hq
  have hloc : ∀ x0 ∈ c2.e.endpoints, (0, x0) ∈ K →
      ∃ r M : ℝ, 0 < r ∧ ∀ p : Plane, 0 ≤ p.1 → rad x0 p < r →
        ‖c2.w.U p‖ ≤ M ∧ ‖c2.w.V p‖ ≤ M := by
    intro x0 hx0 _
    by_cases h0 : x0 = 0
    · rw [h0]
      obtain ⟨C, _⟩ := horizonPole_model_at_end S c1 c2 hκ .left
      have hC' : CornerSliceModel c2.w 0 := by simpa [End.height] using C
      obtain ⟨r_loc, M_loc, hr_pos, hopen⟩ := hC'.halfDisk_currentBound hgram
      exact currentBound_closed_halfDisk_of_open c2.chart hr_pos hopen
    · by_cases hh : x0 = c2.e.h
      · rw [hh]
        obtain ⟨C, _⟩ := horizonPole_model_at_end S c1 c2 hκ .right
        have hC' : CornerSliceModel c2.w c2.e.h := by simpa [End.height] using C
        obtain ⟨r_loc, M_loc, hr_pos, hopen⟩ := hC'.halfDisk_currentBound hgram
        exact currentBound_closed_halfDisk_of_open c2.chart hr_pos hopen
      · exact nonhorizon_endpoint_currentBound S c1 c2 hx0 h0 hh
  obtain ⟨M, hM⟩ := currentBound_on_compact_of_endpoint_bounds c2.chart hK_comp hK_nonneg hloc
  exact ⟨M, fun p hp0 hpC hpx => hM p ⟨⟨hp0, hpC⟩, abs_le.mp hpx⟩⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners
