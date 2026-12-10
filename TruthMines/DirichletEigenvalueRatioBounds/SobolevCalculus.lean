import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concrete Planar $C^1_c(\Omega)$, $H^1_0(\Omega)$, and $W^{1,1}_0(\Omega)$ Calculus

This module develops from Mathlib primitives (`ContDiff`, `HasCompactSupport`, `MeasureTheory.volume`
on `Plane := ℝ × ℝ`, and `InnerProductSpace.Laplacian` on `EuclideanSpace ℝ (Fin 2)`) the full
integration-by-parts and nonlinear power calculus needed for Sections 2–4 of
`papers/dirichlet-eigenvalue-ratio-bounds/main.tex`:

* 2D Fubini + 1D Fundamental Theorem of Calculus proving `∫ p, fderiv ℝ φ p v = 0` for every
  compactly supported `C¹` test function `φ` and direction `v : ℝ × ℝ`,
* Equivalence with Mathlib's `Laplacian` (`Δ`) on `EuclideanSpace ℝ (Fin 2)` and Green's first
  identity `∫ ∇u · ∇φ = ∫ (-Δu) φ` for `C²` functions against `C¹_c(Ω)` test functions,
* Concrete Sobolev closures `MemH1Zero Ω u du` ($H^1_0(\Omega)$) and `MemW11Zero Ω F dF`
  ($W^{1,1}_0(\Omega)$) defined as norm closures of `IsTestFunction Ω` ($C^1_c(\Omega)$),
* Weak integration-by-parts identities `∫ ⟨v, ∇F⟩ = 0` and
  `∫ ℓ ⟨v, ∇F⟩ = -⟨e, v⟩ ∫ F` (`eq:ibp`),
* Closure of `MemH1Zero Ω` under vector space operations, multiplication by affine coordinates on
  bounded open domains (`lem:calculus`(a)), products into `MemW11Zero Ω` (`lem:calculus`(b)), and
  nonnegative bounded fractional powers `u ^ s` for `s > 1` via the `C¹` truncated power
  (`lem:calculus`(c)).
-/

set_option autoImplicit false

open scoped Topology BigOperators ENNReal
open Filter MeasureTheory Set

namespace TruthMines.DirichletEigenvalueRatioBounds

noncomputable section

/-- The Euclidean plane `ℝ × ℝ` equipped with Lebesgue product measure `volume`. -/
abbrev Plane : Type := ℝ × ℝ

/-- Standard Euclidean inner product on `ℝ × ℝ`. -/
def euclidDot (u v : Plane) : ℝ :=
  u.1 * v.1 + u.2 * v.2

@[simp]
lemma euclidDot_comm (u v : Plane) : euclidDot u v = euclidDot v u := by
  unfold euclidDot
  ring

@[simp]
lemma euclidDot_zero_left (v : Plane) : euclidDot (0, 0) v = 0 := by
  simp [euclidDot]

@[simp]
lemma euclidDot_zero_right (u : Plane) : euclidDot u (0, 0) = 0 := by
  simp [euclidDot]

lemma euclidDot_add_right (u v w : Plane) :
    euclidDot u (v.1 + w.1, v.2 + w.2) = euclidDot u v + euclidDot u w := by
  unfold euclidDot
  ring

lemma euclidDot_smul_right (c : ℝ) (u v : Plane) :
    euclidDot u (c * v.1, c * v.2) = c * euclidDot u v := by
  unfold euclidDot
  ring

/-- Orthonormal pair of vectors `(eX, eY)` in `ℝ × ℝ`. -/
def IsOrthonormalPair (eX eY : Plane) : Prop :=
  euclidDot eX eX = 1 ∧ euclidDot eY eY = 1 ∧ euclidDot eX eY = 0

lemma isOrthonormalPair_std : IsOrthonormalPair (1, 0) (0, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [euclidDot]

/-- Parseval identity for any orthonormal pair `(eX, eY)` in `ℝ × ℝ`. -/
theorem IsOrthonormalPair.parseval {eX eY : Plane} (horth : IsOrthonormalPair eX eY)
    (g₁ g₂ : Plane) :
    euclidDot eX g₁ * euclidDot eX g₂ + euclidDot eY g₁ * euclidDot eY g₂ = euclidDot g₁ g₂ := by
  rcases horth with ⟨hXX, hYY, hXY⟩
  unfold euclidDot at *
  have hbd : eX.2 * eY.2 = -(eX.1 * eY.1) := by linarith
  have hsq1 : eX.2 ^ 2 = eY.1 ^ 2 := by
    have h1 : (eX.2 * eY.2) ^ 2 = (eX.1 * eY.1) ^ 2 := by rw [hbd]; ring
    nlinarith
  have hsq2 : eX.1 ^ 2 = eY.2 ^ 2 := by nlinarith
  have hcol1 : eX.1 ^ 2 + eY.1 ^ 2 = 1 := by linarith
  have hcol2 : eX.2 ^ 2 + eY.2 ^ 2 = 1 := by linarith
  have hcol12 : eX.1 * eX.2 + eY.1 * eY.2 = 0 := by
    have h0 : (eX.1 * eX.2 + eY.1 * eY.2) ^ 2 = 0 := by
      calc
        (eX.1 * eX.2 + eY.1 * eY.2) ^ 2
            = eX.1 ^ 2 * eX.2 ^ 2 + 2 * (eX.1 * eY.1) * (eX.2 * eY.2) + eY.1 ^ 2 * eY.2 ^ 2 := by
              ring
        _ = 0 := by rw [hbd, hsq1, ← hsq2]; ring
    nlinarith
  calc
    (eX.1 * g₁.1 + eX.2 * g₁.2) * (eX.1 * g₂.1 + eX.2 * g₂.2) +
        (eY.1 * g₁.1 + eY.2 * g₁.2) * (eY.1 * g₂.1 + eY.2 * g₂.2)
      = (eX.1 ^ 2 + eY.1 ^ 2) * (g₁.1 * g₂.1) +
        (eX.2 ^ 2 + eY.2 ^ 2) * (g₁.2 * g₂.2) +
        (eX.1 * eX.2 + eY.1 * eY.2) * (g₁.1 * g₂.2 + g₁.2 * g₂.1) := by ring
    _ = g₁.1 * g₂.1 + g₁.2 * g₂.2 := by rw [hcol1, hcol2, hcol12]; ring

/-- Gradient of a function `φ : Plane → ℝ` via Fréchet partial derivatives along `(1, 0)` and `(0, 1)`. -/
def planeGrad (φ : Plane → ℝ) (p : Plane) : Plane :=
  (fderiv ℝ φ p (1, 0), fderiv ℝ φ p (0, 1))

lemma fderiv_eq_euclidDot_planeGrad (φ : Plane → ℝ) (p v : Plane) :
    fderiv ℝ φ p v = euclidDot v (planeGrad φ p) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [(fderiv ℝ φ p).map_add, (fderiv ℝ φ p).map_smul, (fderiv ℝ φ p).map_smul]
  simp [planeGrad, euclidDot, smul_eq_mul]

/-! ### Test functions $C^1_c(\Omega)$ and 2D integration by parts -/

/-- A function `φ : Plane → ℝ` belongs to $C^1_c(\Omega)$ when it is `C¹` on `ℝ²`, compactly
supported, and its topological support `tsupport φ` lies inside `Ω`. -/
def IsTestFunction (Ω : Set Plane) (φ : Plane → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

lemma IsTestFunction.zero_outside {Ω : Set Plane} {φ : Plane → ℝ} (hφ : IsTestFunction Ω φ)
    {p : Plane} (hp : p ∉ Ω) :
    φ p = 0 ∧ planeGrad φ p = (0, 0) := by
  have hp_ts : p ∉ tsupport φ := fun h => hp (hφ.2.2 h)
  have hval : φ p = 0 := image_eq_zero_of_notMem_tsupport hp_ts
  have hev : φ =ᶠ[𝓝 p] 0 := by
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    filter_upwards [hopen.mem_nhds hp_ts] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  have hfd : fderiv ℝ φ p = 0 := by
    rw [hev.fderiv_eq]
    simp
  exact ⟨hval, by simp [planeGrad, hfd]⟩

lemma IsTestFunction.hasCompactSupport_fderiv {Ω : Set Plane} {φ : Plane → ℝ}
    (hφ : IsTestFunction Ω φ) (v : Plane) :
    HasCompactSupport (fun p => fderiv ℝ φ p v) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ.2.1 (fun p hp => ?_)
  rw [Function.mem_support] at hp
  by_contra hnot
  have hev : φ =ᶠ[𝓝 p] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  have hfd : fderiv ℝ φ p = 0 := by
    rw [hev.fderiv_eq]
    simp
  exact hp (by simp [hfd])

lemma IsTestFunction.continuous_fderiv_apply {Ω : Set Plane} {φ : Plane → ℝ}
    (hφ : IsTestFunction Ω φ) (v : Plane) :
    Continuous (fun p => fderiv ℝ φ p v) :=
  (hφ.1.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma IsTestFunction.integrable {Ω : Set Plane} {φ : Plane → ℝ} (hφ : IsTestFunction Ω φ) :
    Integrable φ :=
  hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1

lemma IsTestFunction.integrable_fderiv {Ω : Set Plane} {φ : Plane → ℝ}
    (hφ : IsTestFunction Ω φ) (v : Plane) :
    Integrable (fun p => fderiv ℝ φ p v) :=
  (hφ.continuous_fderiv_apply v).integrable_of_hasCompactSupport (hφ.hasCompactSupport_fderiv v)

lemma IsTestFunction.integrable_sq {Ω : Set Plane} {φ : Plane → ℝ} (hφ : IsTestFunction Ω φ) :
    Integrable (fun p => (φ p) ^ 2) := by
  refine (hφ.1.continuous.pow 2).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact hφ.2.1 (fun p hp => subset_tsupport φ ?_)
  rw [Function.mem_support] at hp ⊢
  intro h0
  exact hp (by simp [h0])

lemma IsTestFunction.integrable_fderiv_sq {Ω : Set Plane} {φ : Plane → ℝ}
    (hφ : IsTestFunction Ω φ) (v : Plane) :
    Integrable (fun p => (fderiv ℝ φ p v) ^ 2) := by
  refine ((hφ.continuous_fderiv_apply v).pow 2).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (hφ.hasCompactSupport_fderiv v)
    (fun p hp => subset_tsupport _ ?_)
  rw [Function.mem_support] at hp ⊢
  intro h0
  exact hp (by simp [h0])

/-- 2D Fubini + 1D Fundamental Theorem of Calculus: for every $C^1_c(\Omega)$ test function `φ`
and every direction `v ∈ ℝ²`, `∫ p : ℝ × ℝ, fderiv ℝ φ p v = 0`. -/
theorem IsTestFunction.integral_fderiv_eq_zero {Ω : Set Plane} {φ : Plane → ℝ}
    (hφ : IsTestFunction Ω φ) (v : Plane) :
    ∫ p : Plane, fderiv ℝ φ p v = 0 := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Plane) |>.mp hφ.2.1.isBounded
  have slice_cs_left {ψ : Plane → ℝ} (hcs : HasCompactSupport ψ)
      (hsub : tsupport ψ ⊆ Metric.closedBall 0 R) (y : ℝ) :
      HasCompactSupport (fun x : ℝ => ψ (x, y)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      (fun x hx => ?_)
    have hmem : (x, y) ∈ Metric.closedBall (0 : Plane) R :=
      hsub (subset_tsupport ψ (by simpa [Function.mem_support] using hx))
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, dist_zero_right,
      Real.norm_eq_abs] at hmem
    exact abs_le.mp ((le_max_left _ _).trans hmem)
  have slice_cs_right {ψ : Plane → ℝ} (hcs : HasCompactSupport ψ)
      (hsub : tsupport ψ ⊆ Metric.closedBall 0 R) (x : ℝ) :
      HasCompactSupport (fun y : ℝ => ψ (x, y)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      (fun y hy => ?_)
    have hmem : (x, y) ∈ Metric.closedBall (0 : Plane) R :=
      hsub (subset_tsupport ψ (by simpa [Function.mem_support] using hy))
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.snd_zero, dist_zero_right,
      Real.norm_eq_abs] at hmem
    exact abs_le.mp ((le_max_right _ _).trans hmem)
  have hsub_fd (w : Plane) : tsupport (fun p => fderiv ℝ φ p w) ⊆ Metric.closedBall 0 R := by
    refine (closure_minimal (fun p hp => ?_) (isClosed_tsupport φ)).trans hR
    rw [Function.mem_support] at hp
    by_contra hnot
    have hev : φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have hfd : fderiv ℝ φ p = 0 := by rw [hev.fderiv_eq]; simp
    exact hp (by simp [hfd])
  have h10 : ∫ p : Plane, fderiv ℝ φ p (1, 0) = 0 := by
    change (∫ p : ℝ × ℝ, fderiv ℝ φ p (1, 0) ∂(volume.prod volume)) = 0
    rw [MeasureTheory.integral_prod_symm _ (hφ.integrable_fderiv (1, 0))]
    have slice_zero (y : ℝ) : ∫ x : ℝ, fderiv ℝ φ (x, y) (1, 0) = 0 := by
      have hcs_g := slice_cs_left hφ.2.1 hR y
      have hcs_dg := slice_cs_left (hφ.hasCompactSupport_fderiv (1, 0)) (hsub_fd (1, 0)) y
      have hcont_g : Continuous (fun x : ℝ => φ (x, y)) :=
        hφ.1.continuous.comp (Continuous.prodMk_left y)
      have hcont_dg : Continuous (fun x : ℝ => fderiv ℝ φ (x, y) (1, 0)) :=
        (hφ.continuous_fderiv_apply (1, 0)).comp (Continuous.prodMk_left y)
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => φ (t, y)) (fderiv ℝ φ (x, y) (1, 0)) x := by
        intro x
        have hfd : HasFDerivAt φ (fderiv ℝ φ (x, y)) (x, y) :=
          (hφ.1.differentiable one_ne_zero (x, y)).hasFDerivAt
        have hmk : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
        exact hfd.comp_hasDerivAt x hmk
      exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv
        (hcont_dg.integrable_of_hasCompactSupport hcs_dg)
        (hcont_g.integrable_of_hasCompactSupport hcs_g)
    simp [slice_zero]
  have h01 : ∫ p : Plane, fderiv ℝ φ p (0, 1) = 0 := by
    change (∫ p : ℝ × ℝ, fderiv ℝ φ p (0, 1) ∂(volume.prod volume)) = 0
    rw [MeasureTheory.integral_prod _ (hφ.integrable_fderiv (0, 1))]
    have slice_zero (x : ℝ) : ∫ y : ℝ, fderiv ℝ φ (x, y) (0, 1) = 0 := by
      have hcs_g := slice_cs_right hφ.2.1 hR x
      have hcs_dg := slice_cs_right (hφ.hasCompactSupport_fderiv (0, 1)) (hsub_fd (0, 1)) x
      have hcont_g : Continuous (fun y : ℝ => φ (x, y)) :=
        hφ.1.continuous.comp (Continuous.prodMk_right x)
      have hcont_dg : Continuous (fun y : ℝ => fderiv ℝ φ (x, y) (0, 1)) :=
        (hφ.continuous_fderiv_apply (0, 1)).comp (Continuous.prodMk_right x)
      have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ => φ (x, t)) (fderiv ℝ φ (x, y) (0, 1)) y := by
        intro y
        have hfd : HasFDerivAt φ (fderiv ℝ φ (x, y)) (x, y) :=
          (hφ.1.differentiable one_ne_zero (x, y)).hasFDerivAt
        have hmk : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
          (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
        exact hfd.comp_hasDerivAt y hmk
      exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv
        (hcont_dg.integrable_of_hasCompactSupport hcs_dg)
        (hcont_g.integrable_of_hasCompactSupport hcs_g)
    simp [slice_zero]
  have hdecomp :
      (fun p : Plane => fderiv ℝ φ p v) =
        fun p : Plane => v.1 * fderiv ℝ φ p (1, 0) + v.2 * fderiv ℝ φ p (0, 1) := by
    ext p
    rw [fderiv_eq_euclidDot_planeGrad]
    rfl
  rw [hdecomp, integral_add ((hφ.integrable_fderiv (1, 0)).const_mul v.1)
    ((hφ.integrable_fderiv (0, 1)).const_mul v.2),
    integral_const_mul, integral_const_mul, h10, h01]
  ring

/-! ### Bridge to Mathlib's `Laplacian` and Green's first identity -/

/-- Planar Laplacian `∂_x² u + ∂_y² u` on `Plane = ℝ × ℝ`. -/
def planarLaplacian (u : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ u q (1, 0)) p (1, 0) +
    fderiv ℝ (fun q => fderiv ℝ u q (0, 1)) p (0, 1)

/-- Canonical continuous linear equivalence `Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
def planeEuclideanEquiv : Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv

/-- Agreement of `planarLaplacian` with Mathlib's `InnerProductSpace.instLaplacian` (`Δ`)
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarLaplacian_eq_mathlib_laplacian {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (p : Plane) :
    planarLaplacian u p =
      (Laplacian.laplacian (u ∘ planeEuclideanEquiv.symm)) (planeEuclideanEquiv p) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Plane := planeEuclideanEquiv.symm.toContinuousLinearMap
  have hLp : L (planeEuclideanEquiv p) = p := planeEuclideanEquiv.symm_apply_apply p
  have hstd0 : L ((EuclideanSpace.basisFun (Fin 2) ℝ) 0) = (1, 0) := by
    ext <;> simp [L, planeEuclideanEquiv, EuclideanSpace.basisFun_apply]
  have hstd1 : L ((EuclideanSpace.basisFun (Fin 2) ℝ) 1) = (0, 1) := by
    ext <;> simp [L, planeEuclideanEquiv, EuclideanSpace.basisFun_apply]
  have hlap :=
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (u ∘ planeEuclideanEquiv.symm) (EuclideanSpace.basisFun (Fin 2) ℝ)) (planeEuclideanEquiv p)
  rw [hlap, Fin.sum_univ_two]
  have h2 : ContDiff ℝ 2 (u ∘ L) := hu.comp L.contDiff
  have hu_fd : ContDiff ℝ 1 (fderiv ℝ u) := by
    have h2eq : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
    exact hu.fderiv_right (m := 1) (by simp [h2eq])
  have h2_fd : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) := by
    have h2eq : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
    exact h2.fderiv_right (m := 1) (by simp [h2eq])
  have hdir (e : EuclideanSpace ℝ (Fin 2)) :
      iteratedFDeriv ℝ 2 (u ∘ L) (planeEuclideanEquiv p) ![e, e] =
        fderiv ℝ (fun q : Plane => fderiv ℝ u q (L e)) p (L e) := by
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    unfold bilinearIteratedFDerivTwo
    let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
    have hdf : DifferentiableAt ℝ (fderiv ℝ (u ∘ L)) (planeEuclideanEquiv p) :=
      (h2_fd.differentiable one_ne_zero) (planeEuclideanEquiv p)
    have hcomp_ev :
        fderiv ℝ (fun x => fderiv ℝ (u ∘ L) x e) (planeEuclideanEquiv p) e =
          (fderiv ℝ (fderiv ℝ (u ∘ L)) (planeEuclideanEquiv p) e) e := by
      have hfun : (fun x => fderiv ℝ (u ∘ L) x e) = ev ∘ fderiv ℝ (u ∘ L) := rfl
      rw [hfun, fderiv_comp (planeEuclideanEquiv p) ev.differentiableAt hdf,
        ContinuousLinearMap.fderiv]
      rfl
    have hfun2 :
        (fun x => fderiv ℝ (u ∘ L) x e) = (fun q : Plane => fderiv ℝ u q (L e)) ∘ L := by
      ext x
      have hdu : DifferentiableAt ℝ u (L x) := (hu.differentiable (by norm_num)) (L x)
      change (fderiv ℝ (u ∘ L) x) e = (fderiv ℝ u (L x)) (L e)
      rw [fderiv_comp x hdu L.differentiableAt, ContinuousLinearMap.fderiv]
      rfl
    have hdu1 : DifferentiableAt ℝ (fun q : Plane => fderiv ℝ u q (L e)) p := by
      let evP : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (L e)
      exact evP.differentiableAt.comp p ((hu_fd.differentiable one_ne_zero) p)
    have hcomp_L :
        fderiv ℝ (fun x => fderiv ℝ (u ∘ L) x e) (planeEuclideanEquiv p) e =
          fderiv ℝ (fun q : Plane => fderiv ℝ u q (L e)) p (L e) := by
      rw [hfun2]
      rw [fderiv_comp (planeEuclideanEquiv p) (by simpa [hLp] using hdu1) L.differentiableAt,
        ContinuousLinearMap.fderiv]
      simp [hLp]
    calc
      ((fderiv ℝ (fderiv ℝ (u ∘ L)) (planeEuclideanEquiv p)).toLinearMap₁₂ e) e
          = (fderiv ℝ (fderiv ℝ (u ∘ L)) (planeEuclideanEquiv p) e) e := rfl
      _ = fderiv ℝ (fun x => fderiv ℝ (u ∘ L) x e) (planeEuclideanEquiv p) e := hcomp_ev.symm
      _ = fderiv ℝ (fun q : Plane => fderiv ℝ u q (L e)) p (L e) := hcomp_L
  change planarLaplacian u p =
    iteratedFDeriv ℝ 2 (u ∘ L) (planeEuclideanEquiv p) ![(EuclideanSpace.basisFun (Fin 2) ℝ) 0, (EuclideanSpace.basisFun (Fin 2) ℝ) 0] +
    iteratedFDeriv ℝ 2 (u ∘ L) (planeEuclideanEquiv p) ![(EuclideanSpace.basisFun (Fin 2) ℝ) 1, (EuclideanSpace.basisFun (Fin 2) ℝ) 1]
  rw [hdir, hdir, hstd0, hstd1]
  rfl

/-- Green's first identity on `ℝ × ℝ`: for `u ∈ C²(ℝ²)` and `φ ∈ C¹_c(Ω)`,
`∫ ∇u · ∇φ = ∫ (-Δu) φ`. -/
theorem greens_first_identity_testFunction {Ω : Set Plane} {u φ : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hφ : IsTestFunction Ω φ) :
    ∫ p : Plane, euclidDot (planeGrad u p) (planeGrad φ p) =
      ∫ p : Plane, (-planarLaplacian u p) * φ p := by
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ u) := by
    have h2 : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
    exact hu.fderiv_right (m := 1) (by simp [h2])
  have axis_ibp (v : Plane) :
      ∫ p : Plane, fderiv ℝ u p v * fderiv ℝ φ p v +
        (fderiv ℝ (fun q => fderiv ℝ u q v) p v) * φ p = 0 := by
    let g : Plane → ℝ := fun q => fderiv ℝ u q v
    have hg : ContDiff ℝ 1 g := (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hfd_c1
    have htest : IsTestFunction Ω (fun p => g p * φ p) := by
      refine ⟨hg.mul hφ.1, hφ.2.1.mul_left, ?_⟩
      exact tsupport_mul_subset_right.trans hφ.2.2
    have hzero := htest.integral_fderiv_eq_zero v
    have hprod (p : Plane) :
        fderiv ℝ (fun q => g q * φ q) p v =
          g p * fderiv ℝ φ p v + fderiv ℝ g p v * φ p := by
      have hdg : DifferentiableAt ℝ g p := hg.differentiable one_ne_zero p
      have hdφ : DifferentiableAt ℝ φ p := hφ.1.differentiable one_ne_zero p
      change fderiv ℝ (g * φ) p v = _
      rw [fderiv_mul hdg hdφ]
      simp [smul_eq_mul]; ring
    simpa [g, hprod] using hzero
  have hx := axis_ibp (1, 0)
  have hy := axis_ibp (0, 1)
  have hcg10 : ContDiff ℝ 1 (fun q => fderiv ℝ u q (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd_c1
  have hcg01 : ContDiff ℝ 1 (fun q => fderiv ℝ u q (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd_c1
  have hint_g10 : Integrable (fun p => fderiv ℝ u p (1, 0) * fderiv ℝ φ p (1, 0)) :=
    (hcg10.continuous.mul (hφ.continuous_fderiv_apply (1, 0))).integrable_of_hasCompactSupport
      ((hφ.hasCompactSupport_fderiv (1, 0)).mul_left)
  have hint_g01 : Integrable (fun p => fderiv ℝ u p (0, 1) * fderiv ℝ φ p (0, 1)) :=
    (hcg01.continuous.mul (hφ.continuous_fderiv_apply (0, 1))).integrable_of_hasCompactSupport
      ((hφ.hasCompactSupport_fderiv (0, 1)).mul_left)
  have hint_l10 :
      Integrable (fun p => fderiv ℝ (fun q => fderiv ℝ u q (1, 0)) p (1, 0) * φ p) :=
    (((hcg10.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hφ.1.continuous).integrable_of_hasCompactSupport (hφ.2.1.mul_left)
  have hint_l01 :
      Integrable (fun p => fderiv ℝ (fun q => fderiv ℝ u q (0, 1)) p (0, 1) * φ p) :=
    (((hcg01.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hφ.1.continuous).integrable_of_hasCompactSupport (hφ.2.1.mul_left)
  rw [integral_add hint_g10 hint_l10] at hx
  rw [integral_add hint_g01 hint_l01] at hy
  have hgrad_eq :
      (fun p : Plane => euclidDot (planeGrad u p) (planeGrad φ p)) =
        fun p : Plane =>
          fderiv ℝ u p (1, 0) * fderiv ℝ φ p (1, 0) +
            fderiv ℝ u p (0, 1) * fderiv ℝ φ p (0, 1) := rfl
  have hlap_eq :
      (fun p : Plane => (-planarLaplacian u p) * φ p) =
        fun p : Plane =>
          -(fderiv ℝ (fun q => fderiv ℝ u q (1, 0)) p (1, 0) * φ p +
            fderiv ℝ (fun q => fderiv ℝ u q (0, 1)) p (0, 1) * φ p) := by
    ext p
    unfold planarLaplacian
    ring
  rw [hgrad_eq, integral_add hint_g10 hint_g01, hlap_eq, integral_neg,
    integral_add hint_l10 hint_l01]
  linarith

/-! ### Elementary $L^2$ product integrability and Cauchy–Schwarz -/

lemma integrable_mul_of_integrable_sq {f g : Plane → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    (hf : Integrable (fun p => (f p) ^ 2)) (hg : Integrable (fun p => (g p) ^ 2)) :
    Integrable (fun p => f p * g p) := by
  refine (hf.add hg).mono' (hfm.mul hgm) (ae_of_all _ (fun p => ?_))
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases abs_cases (f p * g p) with ⟨_, hpos⟩ | ⟨_, hneg⟩
  · nlinarith [sq_nonneg (f p - g p)]
  · nlinarith [sq_nonneg (f p + g p)]

lemma integrable_abs_mul_of_integrable_sq {f g : Plane → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    (hf : Integrable (fun p => (f p) ^ 2)) (hg : Integrable (fun p => (g p) ^ 2)) :
    Integrable (fun p => |f p * g p|) :=
  (integrable_mul_of_integrable_sq hfm hgm hf hg).abs

lemma sq_integral_abs_mul_le {f g : Plane → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    (hf : Integrable (fun p => (f p) ^ 2)) (hg : Integrable (fun p => (g p) ^ 2)) :
    (∫ p : Plane, |f p * g p|) ^ 2 ≤ (∫ p : Plane, (f p) ^ 2) * (∫ p : Plane, (g p) ^ 2) := by
  have hfg : Integrable (fun p => |f p * g p|) :=
    integrable_abs_mul_of_integrable_sq hfm hgm hf hg
  have hquad (t : ℝ) :
      0 ≤ (∫ p : Plane, (f p) ^ 2) + 2 * t * (∫ p : Plane, |f p * g p|) +
        t ^ 2 * (∫ p : Plane, (g p) ^ 2) := by
    have hpt :
        (fun p : Plane => (|f p| + t * |g p|) ^ 2) =
          fun p : Plane => ((f p) ^ 2 + 2 * t * |f p * g p|) + t ^ 2 * (g p) ^ 2 := by
      ext p
      rw [abs_mul]
      have hf2 : |f p| ^ 2 = (f p) ^ 2 := sq_abs (f p)
      have hg2 : |g p| ^ 2 = (g p) ^ 2 := sq_abs (g p)
      nlinarith
    have hnn : 0 ≤ ∫ p : Plane, (|f p| + t * |g p|) ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hi12 : Integrable (fun p : Plane => (f p) ^ 2 + 2 * t * |f p * g p|) :=
      hf.add (hfg.const_mul (2 * t))
    rw [hpt, integral_add hi12 (hg.const_mul (t ^ 2)),
      integral_add hf (hfg.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hnn
    linarith
  have hg_nn : 0 ≤ ∫ p : Plane, (g p) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hg_nn with hg0 | hg_pos
  · rw [← hg0, mul_zero]
    have hI_nn : 0 ≤ ∫ p : Plane, |f p * g p| := integral_nonneg (fun _ => abs_nonneg _)
    by_contra hlt
    push Not at hlt
    have hI_pos : 0 < ∫ p : Plane, |f p * g p| := by nlinarith
    set A : ℝ := ∫ p : Plane, (f p) ^ 2
    set B : ℝ := ∫ p : Plane, |f p * g p|
    have hbad := hquad (-(A + 1) / (2 * B))
    rw [← hg0] at hbad
    have hcalc : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by
      field_simp [hI_pos.ne']
    linarith
  · set B : ℝ := ∫ p : Plane, |f p * g p|
    set C : ℝ := ∫ p : Plane, (g p) ^ 2
    have hmin := hquad (-B / C)
    have hmul : 0 ≤ ((∫ p : Plane, (f p) ^ 2) + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C :=
      mul_nonneg hmin hg_pos.le
    have hident :
        ((∫ p : Plane, (f p) ^ 2) + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C =
          (∫ p : Plane, (f p) ^ 2) * C - B ^ 2 := by
      field_simp [hg_pos.ne']
      ring
    linarith

lemma sq_integral_mul_le {f g : Plane → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    (hf : Integrable (fun p => (f p) ^ 2)) (hg : Integrable (fun p => (g p) ^ 2)) :
    (∫ p : Plane, f p * g p) ^ 2 ≤ (∫ p : Plane, (f p) ^ 2) * (∫ p : Plane, (g p) ^ 2) := by
  have habs : |∫ p : Plane, f p * g p| ≤ ∫ p : Plane, |f p * g p| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p => f p * g p)
  have hnn : 0 ≤ |∫ p : Plane, f p * g p| := abs_nonneg _
  have hsq : (∫ p : Plane, f p * g p) ^ 2 ≤ (∫ p : Plane, |f p * g p|) ^ 2 := by
    rw [← sq_abs (∫ p : Plane, f p * g p)]
    nlinarith
  exact hsq.trans (sq_integral_abs_mul_le hfm hgm hf hg)

/-! ### Concrete Sobolev closures $W^{1,1}_0(\Omega)$ and $H^1_0(\Omega)$ -/

/-- Concrete $W^{1,1}_0(\Omega)$ membership as the $W^{1,1}(\mathbb{R}^2)$ norm closure of
$C^1_c(\Omega)$ test functions, carrying an explicit weak gradient `dF : Plane → Plane`. -/
structure MemW11Zero (Ω : Set Plane) (F : Plane → ℝ) (dF : Plane → Plane) : Prop where
  integrable_val : Integrable F
  integrable_grad_fst : Integrable (fun p => (dF p).1)
  integrable_grad_snd : Integrable (fun p => (dF p).2)
  zero_outside : ∀ p, p ∉ Ω → F p = 0 ∧ dF p = (0, 0)
  approx : ∃ ψ : ℕ → Plane → ℝ,
    (∀ n, IsTestFunction Ω (ψ n)) ∧
    Tendsto (fun n => ∫ p : Plane, |ψ n p - F p|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p : Plane, |(planeGrad (ψ n) p).1 - (dF p).1|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p : Plane, |(planeGrad (ψ n) p).2 - (dF p).2|) atTop (𝓝 0)

/-- Concrete $H^1_0(\Omega)$ membership as the $H^1(\mathbb{R}^2)$ norm closure of
$C^1_c(\Omega)$ test functions, carrying an explicit weak gradient `du : Plane → Plane`. -/
structure MemH1Zero (Ω : Set Plane) (u : Plane → ℝ) (du : Plane → Plane) : Prop where
  aestronglyMeasurable_val : AEStronglyMeasurable u volume
  aestronglyMeasurable_grad_fst : AEStronglyMeasurable (fun p => (du p).1) volume
  aestronglyMeasurable_grad_snd : AEStronglyMeasurable (fun p => (du p).2) volume
  integrable_sq : Integrable (fun p => (u p) ^ 2)
  integrable_grad_fst_sq : Integrable (fun p => ((du p).1) ^ 2)
  integrable_grad_snd_sq : Integrable (fun p => ((du p).2) ^ 2)
  zero_outside : ∀ p, p ∉ Ω → u p = 0 ∧ du p = (0, 0)
  approx : ∃ φ : ℕ → Plane → ℝ,
    (∀ n, IsTestFunction Ω (φ n)) ∧
    Tendsto (fun n => ∫ p : Plane, (φ n p - u p) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p : Plane, ((planeGrad (φ n) p).1 - (du p).1) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p : Plane, ((planeGrad (φ n) p).2 - (du p).2) ^ 2) atTop (𝓝 0)

lemma MemW11Zero.integrable_dirDeriv {Ω : Set Plane} {F : Plane → ℝ} {dF : Plane → Plane}
    (hF : MemW11Zero Ω F dF) (v : Plane) :
    Integrable (fun p => euclidDot v (dF p)) :=
  (hF.integrable_grad_fst.const_mul v.1).add (hF.integrable_grad_snd.const_mul v.2)

/-- First integration-by-parts identity (`eq:ibp`): `∫ ⟨v, ∇F⟩ = 0` for all `F ∈ W^{1,1}_0(Ω)`. -/
theorem MemW11Zero.integral_dirDeriv_eq_zero {Ω : Set Plane} {F : Plane → ℝ} {dF : Plane → Plane}
    (hF : MemW11Zero Ω F dF) (v : Plane) :
    ∫ p : Plane, euclidDot v (dF p) = 0 := by
  rcases hF.approx with ⟨ψ, hψ, _, hg1, hg2⟩
  have hlim :
      Tendsto (fun n => |(∫ p : Plane, euclidDot v (planeGrad (ψ n) p)) -
        (∫ p : Plane, euclidDot v (dF p))|) atTop (𝓝 0) := by
    have hupper :
        Tendsto (fun n => |v.1| * (∫ p : Plane, |(planeGrad (ψ n) p).1 - (dF p).1|) +
          |v.2| * (∫ p : Plane, |(planeGrad (ψ n) p).2 - (dF p).2|)) atTop (𝓝 0) := by
      simpa using (hg1.const_mul |v.1|).add (hg2.const_mul |v.2|)
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hupper
    have hint_ψ : Integrable (fun p => euclidDot v (planeGrad (ψ n) p)) := by
      simpa [fderiv_eq_euclidDot_planeGrad] using (hψ n).integrable_fderiv v
    rw [← integral_sub hint_ψ (hF.integrable_dirDeriv v)]
    have h1 :
        |∫ p : Plane, (euclidDot v (planeGrad (ψ n) p) - euclidDot v (dF p))| ≤
          ∫ p : Plane, |euclidDot v (planeGrad (ψ n) p) - euclidDot v (dF p)| := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun p => euclidDot v (planeGrad (ψ n) p) - euclidDot v (dF p))
    have hint1 : Integrable (fun p => |(planeGrad (ψ n) p).1 - (dF p).1|) :=
      (((hψ n).integrable_fderiv (1, 0)).sub hF.integrable_grad_fst).abs
    have hint2 : Integrable (fun p => |(planeGrad (ψ n) p).2 - (dF p).2|) :=
      (((hψ n).integrable_fderiv (0, 1)).sub hF.integrable_grad_snd).abs
    have h2 :
        ∫ p : Plane, |euclidDot v (planeGrad (ψ n) p) - euclidDot v (dF p)| ≤
          ∫ p : Plane, (|v.1| * |(planeGrad (ψ n) p).1 - (dF p).1| +
            |v.2| * |(planeGrad (ψ n) p).2 - (dF p).2|) := by
      refine integral_mono (hint_ψ.sub (hF.integrable_dirDeriv v)).abs
        ((hint1.const_mul |v.1|).add (hint2.const_mul |v.2|)) (fun p => ?_)
      have heq :
          euclidDot v (planeGrad (ψ n) p) - euclidDot v (dF p) =
            v.1 * ((planeGrad (ψ n) p).1 - (dF p).1) +
              v.2 * ((planeGrad (ψ n) p).2 - (dF p).2) := by
        unfold euclidDot
        ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    rw [integral_add (hint1.const_mul |v.1|) (hint2.const_mul |v.2|),
      integral_const_mul, integral_const_mul] at h2
    exact h1.trans h2
  have hzero_n (n : ℕ) : ∫ p : Plane, euclidDot v (planeGrad (ψ n) p) = 0 := by
    simpa [fderiv_eq_euclidDot_planeGrad] using (hψ n).integral_fderiv_eq_zero v
  have hlim' : Tendsto (fun _ : ℕ => |∫ p : Plane, euclidDot v (dF p)|) atTop (𝓝 0) := by
    refine hlim.congr (fun n => ?_)
    rw [hzero_n n, zero_sub, abs_neg]
  have hconst := tendsto_nhds_unique hlim' tendsto_const_nhds
  exact abs_eq_zero.mp hconst.symm


private lemma affine_bound_on_bounded {Ω : Set Plane} (hbdd : Bornology.IsBounded Ω)
    (e : Plane) (c₀ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Ω, |euclidDot e p - c₀| ≤ M := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Plane)] at hbdd
  rcases hbdd with ⟨R, hR⟩
  let R' : ℝ := max R 0
  refine ⟨(|e.1| + |e.2|) * R' + |c₀|, by positivity, fun p hp => ?_⟩
  have hpball := hR hp
  rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right,
    dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs] at hpball
  have hp1 : |p.1| ≤ R' := (le_max_left _ _).trans (hpball.trans (le_max_left R 0))
  have hp2 : |p.2| ≤ R' := (le_max_right _ _).trans (hpball.trans (le_max_left R 0))
  calc
    |euclidDot e p - c₀|
        ≤ |e.1 * p.1 + e.2 * p.2| + |c₀| := abs_sub _ _
    _ ≤ (|e.1 * p.1| + |e.2 * p.2|) + |c₀| := by linarith [abs_add_le (e.1 * p.1) (e.2 * p.2)]
    _ = |e.1| * |p.1| + |e.2| * |p.2| + |c₀| := by rw [abs_mul, abs_mul]
    _ ≤ |e.1| * R' + |e.2| * R' + |c₀| := by
        nlinarith [abs_nonneg e.1, abs_nonneg e.2]
    _ = (|e.1| + |e.2|) * R' + |c₀| := by ring

/-- Second integration-by-parts identity (`eq:ibp`): for `F ∈ W^{1,1}_0(Ω)` on a bounded set `Ω`
and any affine coordinate `ℓ(p) = ⟨e, p⟩ - c₀`,
`∫ ℓ(p) ⟨v, ∇F(p)⟩ dp = -⟨e, v⟩ ∫ F(p) dp`. -/
theorem MemW11Zero.integral_affine_mul_dirDeriv {Ω : Set Plane} (hbdd : Bornology.IsBounded Ω)
    {F : Plane → ℝ} {dF : Plane → Plane} (hF : MemW11Zero Ω F dF)
    (e : Plane) (c₀ : ℝ) (v : Plane) :
    Integrable (fun p => (euclidDot e p - c₀) * euclidDot v (dF p)) ∧
      ∫ p : Plane, (euclidDot e p - c₀) * euclidDot v (dF p) =
        -euclidDot e v * ∫ p : Plane, F p := by
  let ℓ : Plane → ℝ := fun p => euclidDot e p - c₀
  have hcont_ℓ : ContDiff ℝ 1 ℓ :=
    ((contDiff_fst.const_smul e.1).add (contDiff_snd.const_smul e.2)).sub contDiff_const
  obtain ⟨M, hM0, hM⟩ := affine_bound_on_bounded hbdd e c₀
  have hint_prod : Integrable (fun p => ℓ p * euclidDot v (dF p)) := by
    refine ((hF.integrable_dirDeriv v).abs.const_mul M).mono'
      (hcont_ℓ.continuous.aestronglyMeasurable.mul (hF.integrable_dirDeriv v).aestronglyMeasurable)
      (ae_of_all _ (fun p => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hp : p ∈ Ω
    · have h1 := mul_le_mul_of_nonneg_right (hM p hp) (abs_nonneg (euclidDot v (dF p)))
      simpa [ℓ, abs_mul] using h1
    · rw [(hF.zero_outside p hp).2, euclidDot_zero_right, abs_zero, mul_zero]
      simp
  refine ⟨hint_prod, ?_⟩
  rcases hF.approx with ⟨ψ, hψ, hv_lim, hg1, hg2⟩
  have hstep (n : ℕ) :
      ∫ p : Plane, ℓ p * euclidDot v (planeGrad (ψ n) p) =
        -euclidDot e v * ∫ p : Plane, ψ n p := by
    have htest : IsTestFunction Ω (fun p => ℓ p * ψ n p) := by
      refine ⟨hcont_ℓ.mul (hψ n).1, (hψ n).2.1.mul_left, ?_⟩
      exact tsupport_mul_subset_right.trans (hψ n).2.2
    have h0 := htest.integral_fderiv_eq_zero v
    have hfd_ℓ (p : Plane) : fderiv ℝ ℓ p v = euclidDot e v := by
      have hd1 : HasFDerivAt (fun q : Plane => e.1 * q.1) (e.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul e.1
      have hd2 : HasFDerivAt (fun q : Plane => e.2 * q.2) (e.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul e.2
      have hd : HasFDerivAt ℓ
          (e.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + e.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        simpa [ℓ, euclidDot] using (hd1.add hd2).sub_const c₀
      rw [hd.fderiv]
      simp [euclidDot, smul_eq_mul]
    have hprod (p : Plane) :
        fderiv ℝ (fun q => ℓ q * ψ n q) p v =
          euclidDot e v * ψ n p + ℓ p * euclidDot v (planeGrad (ψ n) p) := by
      have hdℓ : DifferentiableAt ℝ ℓ p := hcont_ℓ.differentiable one_ne_zero p
      have hdψ : DifferentiableAt ℝ (ψ n) p := (hψ n).1.differentiable one_ne_zero p
      change fderiv ℝ (ℓ * ψ n) p v = _
      rw [fderiv_mul hdℓ hdψ]
      simp only [add_apply, smul_apply, smul_eq_mul, hfd_ℓ p, fderiv_eq_euclidDot_planeGrad]
      ring
    have hint1 : Integrable (fun p => euclidDot e v * ψ n p) :=
      (hψ n).integrable.const_mul (euclidDot e v)
    have hint2 : Integrable (fun p => ℓ p * euclidDot v (planeGrad (ψ n) p)) := by
      have hraw : Integrable (fun p => ℓ p * fderiv ℝ (ψ n) p v) :=
        (hcont_ℓ.continuous.mul ((hψ n).continuous_fderiv_apply v)).integrable_of_hasCompactSupport
          (((hψ n).hasCompactSupport_fderiv v).mul_left)
      exact hraw.congr (ae_of_all _ (fun p => by dsimp only; rw [fderiv_eq_euclidDot_planeGrad]))
    simp_rw [hprod] at h0
    rw [integral_add hint1 hint2, integral_const_mul] at h0
    linarith
  have hlim_rhs :
      Tendsto (fun n => -euclidDot e v * ∫ p : Plane, ψ n p) atTop
        (𝓝 (-euclidDot e v * ∫ p : Plane, F p)) := by
    refine Tendsto.const_mul (-euclidDot e v) ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hv_lim ε hε] with n hn
    rw [Real.dist_eq] at hn ⊢
    rw [sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))] at hn
    rw [← integral_sub (hψ n).integrable hF.integrable_val]
    have hle :
        |∫ p : Plane, (ψ n p - F p)| ≤ ∫ p : Plane, |ψ n p - F p| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p => ψ n p - F p)
    exact lt_of_le_of_lt hle hn
  have hlim_lhs :
      Tendsto (fun n => ∫ p : Plane, ℓ p * euclidDot v (planeGrad (ψ n) p)) atTop
        (𝓝 (∫ p : Plane, ℓ p * euclidDot v (dF p))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hupper :
        Tendsto (fun n => M * (|v.1| * (∫ p : Plane, |(planeGrad (ψ n) p).1 - (dF p).1|) +
          |v.2| * (∫ p : Plane, |(planeGrad (ψ n) p).2 - (dF p).2|))) atTop (𝓝 0) := by
      simpa using ((hg1.const_mul |v.1|).add (hg2.const_mul |v.2|)).const_mul M
    filter_upwards [Metric.tendsto_nhds.mp hupper ε hε] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    rw [Real.dist_eq]
    have hint_n : Integrable (fun p => ℓ p * euclidDot v (planeGrad (ψ n) p)) := by
      have hraw : Integrable (fun p => ℓ p * fderiv ℝ (ψ n) p v) :=
        (hcont_ℓ.continuous.mul ((hψ n).continuous_fderiv_apply v)).integrable_of_hasCompactSupport
          (((hψ n).hasCompactSupport_fderiv v).mul_left)
      exact hraw.congr (ae_of_all _ (fun p => by dsimp only; rw [fderiv_eq_euclidDot_planeGrad]))
    rw [← integral_sub hint_n hint_prod]
    have h1 :
        |∫ p : Plane, (ℓ p * euclidDot v (planeGrad (ψ n) p) - ℓ p * euclidDot v (dF p))| ≤
          ∫ p : Plane, |ℓ p * euclidDot v (planeGrad (ψ n) p) - ℓ p * euclidDot v (dF p)| := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm
          (fun p => ℓ p * euclidDot v (planeGrad (ψ n) p) - ℓ p * euclidDot v (dF p))
    have hint1 : Integrable (fun p => |(planeGrad (ψ n) p).1 - (dF p).1|) :=
      (((hψ n).integrable_fderiv (1, 0)).sub hF.integrable_grad_fst).abs
    have hint2 : Integrable (fun p => |(planeGrad (ψ n) p).2 - (dF p).2|) :=
      (((hψ n).integrable_fderiv (0, 1)).sub hF.integrable_grad_snd).abs
    have h2 :
        ∫ p : Plane, |ℓ p * euclidDot v (planeGrad (ψ n) p) - ℓ p * euclidDot v (dF p)| ≤
          ∫ p : Plane, M * (|v.1| * |(planeGrad (ψ n) p).1 - (dF p).1| +
            |v.2| * |(planeGrad (ψ n) p).2 - (dF p).2|) := by
      refine integral_mono (hint_n.sub hint_prod).abs
        (((hint1.const_mul |v.1|).add (hint2.const_mul |v.2|)).const_mul M) (fun p => ?_)
      by_cases hp : p ∈ Ω
      · have heq :
            ℓ p * euclidDot v (planeGrad (ψ n) p) - ℓ p * euclidDot v (dF p) =
              ℓ p * (v.1 * ((planeGrad (ψ n) p).1 - (dF p).1) +
                v.2 * ((planeGrad (ψ n) p).2 - (dF p).2)) := by
          unfold euclidDot
          ring
        rw [heq, abs_mul]
        have htri :
            |v.1 * ((planeGrad (ψ n) p).1 - (dF p).1) +
                v.2 * ((planeGrad (ψ n) p).2 - (dF p).2)| ≤
              |v.1| * |(planeGrad (ψ n) p).1 - (dF p).1| +
                |v.2| * |(planeGrad (ψ n) p).2 - (dF p).2| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        exact mul_le_mul (hM p hp) htri (abs_nonneg _) hM0
      · rw [((hψ n).zero_outside hp).2, (hF.zero_outside p hp).2]
        simp
    rw [integral_const_mul, integral_add (hint1.const_mul |v.1|) (hint2.const_mul |v.2|),
      integral_const_mul, integral_const_mul] at h2
    have hnn_rhs :
        0 ≤ M * ((|v.1| * ∫ p : Plane, |(planeGrad (ψ n) p).1 - (dF p).1|) +
          (|v.2| * ∫ p : Plane, |(planeGrad (ψ n) p).2 - (dF p).2|)) := by
      positivity
    rw [abs_of_nonneg hnn_rhs] at hn
    exact lt_of_le_of_lt (h1.trans h2) hn
  simp_rw [hstep] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-! ### Closure properties of $H^1_0(\Omega)$ (`lem:calculus`(a), (b), (c)) -/

lemma MemH1Zero.integrable_mul {Ω : Set Plane} {u w : Plane → ℝ} {du dw : Plane → Plane}
    (hu : MemH1Zero Ω u du) (hw : MemH1Zero Ω w dw) :
    Integrable (fun p => u p * w p) :=
  integrable_mul_of_integrable_sq hu.aestronglyMeasurable_val hw.aestronglyMeasurable_val
    hu.integrable_sq hw.integrable_sq

lemma MemH1Zero.integrable_grad_dot {Ω : Set Plane} {u w : Plane → ℝ} {du dw : Plane → Plane}
    (hu : MemH1Zero Ω u du) (hw : MemH1Zero Ω w dw) :
    Integrable (fun p => euclidDot (du p) (dw p)) :=
  (integrable_mul_of_integrable_sq hu.aestronglyMeasurable_grad_fst hw.aestronglyMeasurable_grad_fst
    hu.integrable_grad_fst_sq hw.integrable_grad_fst_sq).add
  (integrable_mul_of_integrable_sq hu.aestronglyMeasurable_grad_snd hw.aestronglyMeasurable_grad_snd
    hu.integrable_grad_snd_sq hw.integrable_grad_snd_sq)

lemma MemH1Zero.integrable_dirDeriv_sq {Ω : Set Plane} {u : Plane → ℝ} {du : Plane → Plane}
    (hu : MemH1Zero Ω u du) (v : Plane) :
    Integrable (fun p => (euclidDot v (du p)) ^ 2) := by
  have h1 := hu.integrable_grad_fst_sq.const_mul (2 * v.1 ^ 2)
  have h2 := hu.integrable_grad_snd_sq.const_mul (2 * v.2 ^ 2)
  refine (h1.add h2).mono'
    (((hu.aestronglyMeasurable_grad_fst.const_mul v.1).add
      (hu.aestronglyMeasurable_grad_snd.const_mul v.2)).pow 2)
    (ae_of_all _ (fun p => ?_))
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold euclidDot
  nlinarith [sq_nonneg (v.1 * (du p).1 - v.2 * (du p).2)]

theorem MemH1Zero.smul {Ω : Set Plane} {u : Plane → ℝ} {du : Plane → Plane}
    (hu : MemH1Zero Ω u du) (c : ℝ) :
    MemH1Zero Ω (fun p => c * u p) (fun p => (c * (du p).1, c * (du p).2)) := by
  rcases hu.approx with ⟨φ, hφ, hv, hg1, hg2⟩
  refine
    { aestronglyMeasurable_val := hu.aestronglyMeasurable_val.const_mul c
      aestronglyMeasurable_grad_fst := hu.aestronglyMeasurable_grad_fst.const_mul c
      aestronglyMeasurable_grad_snd := hu.aestronglyMeasurable_grad_snd.const_mul c
      integrable_sq := by
        simpa [mul_pow] using hu.integrable_sq.const_mul (c ^ 2)
      integrable_grad_fst_sq := by
        simpa [mul_pow] using hu.integrable_grad_fst_sq.const_mul (c ^ 2)
      integrable_grad_snd_sq := by
        simpa [mul_pow] using hu.integrable_grad_snd_sq.const_mul (c ^ 2)
      zero_outside := fun p hp => by
        obtain ⟨h1, h2⟩ := hu.zero_outside p hp
        simp [h1, h2]
      approx := ⟨fun n p => c * φ n p, fun n => ?_, ?_, ?_, ?_⟩ }
  · refine ⟨contDiff_const.mul (hφ n).1, (hφ n).2.1.mul_left, ?_⟩
    exact tsupport_mul_subset_right.trans (hφ n).2.2
  · have heq : (fun n => ∫ p : Plane, (c * φ n p - c * u p) ^ 2) =
        fun n => c ^ 2 * ∫ p : Plane, (φ n p - u p) ^ 2 := by
      ext n
      rw [← integral_const_mul]
      congr 1
      ext p
      ring
    rw [heq]
    simpa using hv.const_mul (c ^ 2)
  · have heq : (fun n => ∫ p : Plane, ((planeGrad (fun q => c * φ n q) p).1 - c * (du p).1) ^ 2) =
        fun n => c ^ 2 * ∫ p : Plane, ((planeGrad (φ n) p).1 - (du p).1) ^ 2 := by
      ext n
      rw [← integral_const_mul]
      congr 1
      ext p
      have hd : fderiv ℝ (fun q => c * φ n q) p (1, 0) = c * fderiv ℝ (φ n) p (1, 0) := by
        rw [fderiv_const_mul ((hφ n).1.differentiable one_ne_zero p)]
        simp [smul_eq_mul]
      simp only [planeGrad, hd]
      ring
    rw [heq]
    simpa using hg1.const_mul (c ^ 2)
  · have heq : (fun n => ∫ p : Plane, ((planeGrad (fun q => c * φ n q) p).2 - c * (du p).2) ^ 2) =
        fun n => c ^ 2 * ∫ p : Plane, ((planeGrad (φ n) p).2 - (du p).2) ^ 2 := by
      ext n
      rw [← integral_const_mul]
      congr 1
      ext p
      have hd : fderiv ℝ (fun q => c * φ n q) p (0, 1) = c * fderiv ℝ (φ n) p (0, 1) := by
        rw [fderiv_const_mul ((hφ n).1.differentiable one_ne_zero p)]
        simp [smul_eq_mul]
      simp only [planeGrad, hd]
      ring
    rw [heq]
    simpa using hg2.const_mul (c ^ 2)

theorem MemH1Zero.neg {Ω : Set Plane} {u : Plane → ℝ} {du : Plane → Plane}
    (hu : MemH1Zero Ω u du) :
    MemH1Zero Ω (fun p => -u p) (fun p => (-(du p).1, -(du p).2)) := by
  simpa using hu.smul (-1)

theorem MemH1Zero.add {Ω : Set Plane} {u w : Plane → ℝ} {du dw : Plane → Plane}
    (hu : MemH1Zero Ω u du) (hw : MemH1Zero Ω w dw) :
    MemH1Zero Ω (fun p => u p + w p)
      (fun p => ((du p).1 + (dw p).1, (du p).2 + (dw p).2)) := by
  rcases hu.approx with ⟨φ, hφ, hvu, hgu1, hgu2⟩
  rcases hw.approx with ⟨χ, hχ, hvw, hgw1, hgw2⟩
  have sq_add_bound {a b : Plane → ℝ}
      (ham : AEStronglyMeasurable a volume) (hbm : AEStronglyMeasurable b volume)
      (ha : Integrable (fun p => (a p) ^ 2)) (hb : Integrable (fun p => (b p) ^ 2)) :
      Integrable (fun p => (a p + b p) ^ 2) := by
    refine ((ha.const_mul 2).add (hb.const_mul 2)).mono' ((ham.add hbm).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (a p - b p)]
  refine
    { aestronglyMeasurable_val := hu.aestronglyMeasurable_val.add hw.aestronglyMeasurable_val
      aestronglyMeasurable_grad_fst :=
        hu.aestronglyMeasurable_grad_fst.add hw.aestronglyMeasurable_grad_fst
      aestronglyMeasurable_grad_snd :=
        hu.aestronglyMeasurable_grad_snd.add hw.aestronglyMeasurable_grad_snd
      integrable_sq := sq_add_bound hu.aestronglyMeasurable_val hw.aestronglyMeasurable_val
        hu.integrable_sq hw.integrable_sq
      integrable_grad_fst_sq :=
        sq_add_bound hu.aestronglyMeasurable_grad_fst hw.aestronglyMeasurable_grad_fst
          hu.integrable_grad_fst_sq hw.integrable_grad_fst_sq
      integrable_grad_snd_sq :=
        sq_add_bound hu.aestronglyMeasurable_grad_snd hw.aestronglyMeasurable_grad_snd
          hu.integrable_grad_snd_sq hw.integrable_grad_snd_sq
      zero_outside := fun p hp => by
        obtain ⟨h1, h2⟩ := hu.zero_outside p hp
        obtain ⟨h3, h4⟩ := hw.zero_outside p hp
        simp [h1, h2, h3, h4]
      approx := ⟨fun n p => φ n p + χ n p, fun n => ?_, ?_, ?_, ?_⟩ }
  · refine ⟨(hφ n).1.add (hχ n).1, (hφ n).2.1.add (hχ n).2.1, ?_⟩
    exact (tsupport_add (φ n) (χ n)).trans (union_subset (hφ n).2.2 (hχ n).2.2)
  · have hup :
        Tendsto (fun n => 2 * (∫ p : Plane, (φ n p - u p) ^ 2) +
          2 * (∫ p : Plane, (χ n p - w p) ^ 2)) atTop (𝓝 0) := by
      simpa using (hvu.const_mul 2).add (hvw.const_mul 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu : Integrable (fun p => (φ n p - u p) ^ 2) :=
      sq_add_bound (hφ n).1.continuous.aestronglyMeasurable hu.aestronglyMeasurable_val.neg
        (hφ n).integrable_sq (by simpa using hu.integrable_sq)
    have hiw : Integrable (fun p => (χ n p - w p) ^ 2) :=
      sq_add_bound (hχ n).1.continuous.aestronglyMeasurable hw.aestronglyMeasurable_val.neg
        (hχ n).integrable_sq (by simpa using hw.integrable_sq)
    have hisum : Integrable (fun p => ((φ n p + χ n p) - (u p + w p)) ^ 2) := by
      have heq : (fun p => ((φ n p + χ n p) - (u p + w p)) ^ 2) =
          fun p => ((φ n p - u p) + (χ n p - w p)) ^ 2 := by ext p; ring
      rw [heq]
      exact sq_add_bound
        ((hφ n).1.continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable_val)
        ((hχ n).1.continuous.aestronglyMeasurable.sub hw.aestronglyMeasurable_val) hiu hiw
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiu.const_mul 2) (hiw.const_mul 2)]
    refine integral_mono hisum ((hiu.const_mul 2).add (hiw.const_mul 2)) (fun p => ?_)
    dsimp only
    nlinarith [sq_nonneg ((φ n p - u p) - (χ n p - w p))]
  · have hup :
        Tendsto (fun n => 2 * (∫ p : Plane, ((planeGrad (φ n) p).1 - (du p).1) ^ 2) +
          2 * (∫ p : Plane, ((planeGrad (χ n) p).1 - (dw p).1) ^ 2)) atTop (𝓝 0) := by
      simpa using (hgu1.const_mul 2).add (hgw1.const_mul 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu : Integrable (fun p => ((planeGrad (φ n) p).1 - (du p).1) ^ 2) :=
      sq_add_bound ((hφ n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable
        hu.aestronglyMeasurable_grad_fst.neg ((hφ n).integrable_fderiv_sq (1, 0))
        (by simpa using hu.integrable_grad_fst_sq)
    have hiw : Integrable (fun p => ((planeGrad (χ n) p).1 - (dw p).1) ^ 2) :=
      sq_add_bound ((hχ n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable
        hw.aestronglyMeasurable_grad_fst.neg ((hχ n).integrable_fderiv_sq (1, 0))
        (by simpa using hw.integrable_grad_fst_sq)
    have hgrad_add (p : Plane) :
        (planeGrad (fun q => φ n q + χ n q) p).1 =
          (planeGrad (φ n) p).1 + (planeGrad (χ n) p).1 := by
      change fderiv ℝ (φ n + χ n) p (1, 0) = _
      rw [fderiv_add ((hφ n).1.differentiable one_ne_zero p) ((hχ n).1.differentiable one_ne_zero p)]
      rfl
    have hisum :
        Integrable (fun p => ((planeGrad (fun q => φ n q + χ n q) p).1 - ((du p).1 + (dw p).1)) ^ 2) := by
      have heq :
          (fun p => ((planeGrad (fun q => φ n q + χ n q) p).1 - ((du p).1 + (dw p).1)) ^ 2) =
            fun p => (((planeGrad (φ n) p).1 - (du p).1) + ((planeGrad (χ n) p).1 - (dw p).1)) ^ 2 := by
        ext p; rw [hgrad_add p]; ring
      rw [heq]
      exact sq_add_bound
        (((hφ n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable.sub hu.aestronglyMeasurable_grad_fst)
        (((hχ n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable.sub hw.aestronglyMeasurable_grad_fst)
        hiu hiw
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiu.const_mul 2) (hiw.const_mul 2)]
    refine integral_mono hisum ((hiu.const_mul 2).add (hiw.const_mul 2)) (fun p => ?_)
    dsimp only
    rw [hgrad_add p]
    nlinarith [sq_nonneg (((planeGrad (φ n) p).1 - (du p).1) - ((planeGrad (χ n) p).1 - (dw p).1))]
  · have hup :
        Tendsto (fun n => 2 * (∫ p : Plane, ((planeGrad (φ n) p).2 - (du p).2) ^ 2) +
          2 * (∫ p : Plane, ((planeGrad (χ n) p).2 - (dw p).2) ^ 2)) atTop (𝓝 0) := by
      simpa using (hgu2.const_mul 2).add (hgw2.const_mul 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu : Integrable (fun p => ((planeGrad (φ n) p).2 - (du p).2) ^ 2) :=
      sq_add_bound ((hφ n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable
        hu.aestronglyMeasurable_grad_snd.neg ((hφ n).integrable_fderiv_sq (0, 1))
        (by simpa using hu.integrable_grad_snd_sq)
    have hiw : Integrable (fun p => ((planeGrad (χ n) p).2 - (dw p).2) ^ 2) :=
      sq_add_bound ((hχ n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable
        hw.aestronglyMeasurable_grad_snd.neg ((hχ n).integrable_fderiv_sq (0, 1))
        (by simpa using hw.integrable_grad_snd_sq)
    have hgrad_add (p : Plane) :
        (planeGrad (fun q => φ n q + χ n q) p).2 =
          (planeGrad (φ n) p).2 + (planeGrad (χ n) p).2 := by
      change fderiv ℝ (φ n + χ n) p (0, 1) = _
      rw [fderiv_add ((hφ n).1.differentiable one_ne_zero p) ((hχ n).1.differentiable one_ne_zero p)]
      rfl
    have hisum :
        Integrable (fun p => ((planeGrad (fun q => φ n q + χ n q) p).2 - ((du p).2 + (dw p).2)) ^ 2) := by
      have heq :
          (fun p => ((planeGrad (fun q => φ n q + χ n q) p).2 - ((du p).2 + (dw p).2)) ^ 2) =
            fun p => (((planeGrad (φ n) p).2 - (du p).2) + ((planeGrad (χ n) p).2 - (dw p).2)) ^ 2 := by
        ext p; rw [hgrad_add p]; ring
      rw [heq]
      exact sq_add_bound
        (((hφ n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable.sub hu.aestronglyMeasurable_grad_snd)
        (((hχ n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable.sub hw.aestronglyMeasurable_grad_snd)
        hiu hiw
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiu.const_mul 2) (hiw.const_mul 2)]
    refine integral_mono hisum ((hiu.const_mul 2).add (hiw.const_mul 2)) (fun p => ?_)
    dsimp only
    rw [hgrad_add p]
    nlinarith [sq_nonneg (((planeGrad (φ n) p).2 - (du p).2) - ((planeGrad (χ n) p).2 - (dw p).2))]

theorem MemH1Zero.sub {Ω : Set Plane} {u w : Plane → ℝ} {du dw : Plane → Plane}
    (hu : MemH1Zero Ω u du) (hw : MemH1Zero Ω w dw) :
    MemH1Zero Ω (fun p => u p - w p)
      (fun p => ((du p).1 - (dw p).1, (du p).2 - (dw p).2)) := by
  simpa [sub_eq_add_neg] using hu.add hw.neg

/-- Lemma 2.3(a) (`lem:calculus`(a)): on a bounded set `Ω ⊂ ℝ²`, multiplying `u ∈ H^1_0(Ω)`
by an affine function `ℓ(p) = ⟨w, p⟩ - c₀` produces an element of `H^1_0(Ω)` with weak gradient
`u w + ℓ ∇u`. -/
theorem MemH1Zero.affine_mul {Ω : Set Plane} (hbdd : Bornology.IsBounded Ω)
    {u : Plane → ℝ} {du : Plane → Plane} (hu : MemH1Zero Ω u du)
    (w : Plane) (c₀ : ℝ) :
    MemH1Zero Ω (fun p => (euclidDot w p - c₀) * u p)
      (fun p => (w.1 * u p + (euclidDot w p - c₀) * (du p).1,
        w.2 * u p + (euclidDot w p - c₀) * (du p).2)) := by
  let ℓ : Plane → ℝ := fun p => euclidDot w p - c₀
  have hcont_ℓ : ContDiff ℝ 1 ℓ :=
    ((contDiff_fst.const_smul w.1).add (contDiff_snd.const_smul w.2)).sub contDiff_const
  obtain ⟨M, hM0, hM⟩ := affine_bound_on_bounded hbdd w c₀
  rcases hu.approx with ⟨φ, hφ, hv, hg1, hg2⟩
  have hfd_ℓ (p v : Plane) : fderiv ℝ ℓ p v = euclidDot w v := by
    have hd1 : HasFDerivAt (fun q : Plane => w.1 * q.1) (w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul w.1
    have hd2 : HasFDerivAt (fun q : Plane => w.2 * q.2) (w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul w.2
    have hd : HasFDerivAt ℓ
        (w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      simpa [ℓ, euclidDot] using (hd1.add hd2).sub_const c₀
    rw [hd.fderiv]
    simp [euclidDot, smul_eq_mul]
  have sq_diff_int {a b : Plane → ℝ}
      (ham : AEStronglyMeasurable a volume) (hbm : AEStronglyMeasurable b volume)
      (ha : Integrable (fun p => (a p) ^ 2)) (hb : Integrable (fun p => (b p) ^ 2)) :
      Integrable (fun p => (a p - b p) ^ 2) := by
    refine ((ha.const_mul 2).add (hb.const_mul 2)).mono' ((ham.sub hbm).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (a p + b p)]
  have hint_ℓu : Integrable (fun p => (ℓ p * u p) ^ 2) := by
    refine (hu.integrable_sq.const_mul (M ^ 2)).mono'
      ((hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_val).pow 2)
      (ae_of_all _ (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ Ω
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p hp) 2
      rw [sq_abs] at h1
      have heq : (ℓ p * u p) ^ 2 = (euclidDot w p - c₀) ^ 2 * (u p) ^ 2 := by dsimp only [ℓ]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · rw [(hu.zero_outside p hp).1]
      simp
  have hint_g1 : Integrable (fun p => (w.1 * u p + ℓ p * (du p).1) ^ 2) := by
    refine ((hu.integrable_sq.const_mul (2 * w.1 ^ 2)).add
      (hu.integrable_grad_fst_sq.const_mul (2 * M ^ 2))).mono'
      (((hu.aestronglyMeasurable_val.const_mul w.1).add
        (hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_grad_fst)).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ Ω
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p hp) 2
      rw [sq_abs] at h1
      have h2 : (ℓ p * (du p).1) ^ 2 ≤ M ^ 2 * ((du p).1) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      nlinarith [sq_nonneg (w.1 * u p - ℓ p * (du p).1)]
    · obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
      simp [hu0, hdu0]
  have hint_g2 : Integrable (fun p => (w.2 * u p + ℓ p * (du p).2) ^ 2) := by
    refine ((hu.integrable_sq.const_mul (2 * w.2 ^ 2)).add
      (hu.integrable_grad_snd_sq.const_mul (2 * M ^ 2))).mono'
      (((hu.aestronglyMeasurable_val.const_mul w.2).add
        (hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_grad_snd)).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hp : p ∈ Ω
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p hp) 2
      rw [sq_abs] at h1
      have h2 : (ℓ p * (du p).2) ^ 2 ≤ M ^ 2 * ((du p).2) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      nlinarith [sq_nonneg (w.2 * u p - ℓ p * (du p).2)]
    · obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
      simp [hu0, hdu0]
  have htest_n (n : ℕ) : IsTestFunction Ω (fun q => ℓ q * φ n q) := by
    refine ⟨hcont_ℓ.mul (hφ n).1, (hφ n).2.1.mul_left, ?_⟩
    exact tsupport_mul_subset_right.trans (hφ n).2.2
  refine
    { aestronglyMeasurable_val :=
        hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_val
      aestronglyMeasurable_grad_fst :=
        (hu.aestronglyMeasurable_val.const_mul w.1).add
          (hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_grad_fst)
      aestronglyMeasurable_grad_snd :=
        (hu.aestronglyMeasurable_val.const_mul w.2).add
          (hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_grad_snd)
      integrable_sq := hint_ℓu
      integrable_grad_fst_sq := hint_g1
      integrable_grad_snd_sq := hint_g2
      zero_outside := fun p hp => by
        obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
        simp [hu0, hdu0]
      approx := ⟨fun n p => ℓ p * φ n p, htest_n, ?_, ?_, ?_⟩ }
  · have hup : Tendsto (fun n => M ^ 2 * ∫ p : Plane, (φ n p - u p) ^ 2) atTop (𝓝 0) := by
      simpa using hv.const_mul (M ^ 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu := sq_diff_int (hφ n).1.continuous.aestronglyMeasurable hu.aestronglyMeasurable_val
      (hφ n).integrable_sq hu.integrable_sq
    have hiℓ := sq_diff_int (htest_n n).1.continuous.aestronglyMeasurable
      (hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_val)
      (htest_n n).integrable_sq hint_ℓu
    rw [← integral_const_mul]
    refine integral_mono hiℓ (hiu.const_mul (M ^ 2)) (fun p => ?_)
    dsimp only
    by_cases hp : p ∈ Ω
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p hp) 2
      rw [sq_abs] at h1
      have heq : (ℓ p * φ n p - ℓ p * u p) ^ 2 = (ℓ p) ^ 2 * (φ n p - u p) ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · rw [((hφ n).zero_outside hp).1, (hu.zero_outside p hp).1]
      simp
  · have hup :
        Tendsto (fun n => 2 * w.1 ^ 2 * (∫ p : Plane, (φ n p - u p) ^ 2) +
          2 * M ^ 2 * (∫ p : Plane, ((planeGrad (φ n) p).1 - (du p).1) ^ 2)) atTop (𝓝 0) := by
      simpa using (hv.const_mul (2 * w.1 ^ 2)).add (hg1.const_mul (2 * M ^ 2))
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu := sq_diff_int (hφ n).1.continuous.aestronglyMeasurable hu.aestronglyMeasurable_val
      (hφ n).integrable_sq hu.integrable_sq
    have hig : Integrable (fun p => ((planeGrad (φ n) p).1 - (du p).1) ^ 2) := sq_diff_int ((hφ n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable
      hu.aestronglyMeasurable_grad_fst ((hφ n).integrable_fderiv_sq (1, 0)) hu.integrable_grad_fst_sq
    have hilhs := sq_diff_int ((htest_n n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable
      ((hu.aestronglyMeasurable_val.const_mul w.1).add
        (hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_grad_fst))
      ((htest_n n).integrable_fderiv_sq (1, 0)) hint_g1
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiu.const_mul (2 * w.1 ^ 2)) (hig.const_mul (2 * M ^ 2))]
    refine integral_mono hilhs
      ((hiu.const_mul (2 * w.1 ^ 2)).add (hig.const_mul (2 * M ^ 2))) (fun p => ?_)
    dsimp only
    have hprod :
        (planeGrad (fun q => ℓ q * φ n q) p).1 = w.1 * φ n p + ℓ p * (planeGrad (φ n) p).1 := by
      change fderiv ℝ (ℓ * φ n) p (1, 0) = _
      rw [fderiv_mul (hcont_ℓ.differentiable one_ne_zero p) ((hφ n).1.differentiable one_ne_zero p)]
      simp only [add_apply, smul_apply, smul_eq_mul, hfd_ℓ p (1, 0), euclidDot, planeGrad]
      ring
    rw [hprod]
    by_cases hp : p ∈ Ω
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p hp) 2
      rw [sq_abs] at h1
      have h2 : (ℓ p) ^ 2 * ((planeGrad (φ n) p).1 - (du p).1) ^ 2 ≤
          M ^ 2 * ((planeGrad (φ n) p).1 - (du p).1) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      nlinarith [sq_nonneg (w.1 * (φ n p - u p) - ℓ p * ((planeGrad (φ n) p).1 - (du p).1))]
    · rw [((hφ n).zero_outside hp).1, ((hφ n).zero_outside hp).2,
        (hu.zero_outside p hp).1, (hu.zero_outside p hp).2]
      simp
  · have hup :
        Tendsto (fun n => 2 * w.2 ^ 2 * (∫ p : Plane, (φ n p - u p) ^ 2) +
          2 * M ^ 2 * (∫ p : Plane, ((planeGrad (φ n) p).2 - (du p).2) ^ 2)) atTop (𝓝 0) := by
      simpa using (hv.const_mul (2 * w.2 ^ 2)).add (hg2.const_mul (2 * M ^ 2))
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
    have hiu := sq_diff_int (hφ n).1.continuous.aestronglyMeasurable hu.aestronglyMeasurable_val
      (hφ n).integrable_sq hu.integrable_sq
    have hig : Integrable (fun p => ((planeGrad (φ n) p).2 - (du p).2) ^ 2) := sq_diff_int ((hφ n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable
      hu.aestronglyMeasurable_grad_snd ((hφ n).integrable_fderiv_sq (0, 1)) hu.integrable_grad_snd_sq
    have hilhs := sq_diff_int ((htest_n n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable
      ((hu.aestronglyMeasurable_val.const_mul w.2).add
        (hcont_ℓ.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable_grad_snd))
      ((htest_n n).integrable_fderiv_sq (0, 1)) hint_g2
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiu.const_mul (2 * w.2 ^ 2)) (hig.const_mul (2 * M ^ 2))]
    refine integral_mono hilhs
      ((hiu.const_mul (2 * w.2 ^ 2)).add (hig.const_mul (2 * M ^ 2))) (fun p => ?_)
    dsimp only
    have hprod :
        (planeGrad (fun q => ℓ q * φ n q) p).2 = w.2 * φ n p + ℓ p * (planeGrad (φ n) p).2 := by
      change fderiv ℝ (ℓ * φ n) p (0, 1) = _
      rw [fderiv_mul (hcont_ℓ.differentiable one_ne_zero p) ((hφ n).1.differentiable one_ne_zero p)]
      simp only [add_apply, smul_apply, smul_eq_mul, hfd_ℓ p (0, 1), euclidDot, planeGrad]
      ring
    rw [hprod]
    by_cases hp : p ∈ Ω
    · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p hp) 2
      rw [sq_abs] at h1
      have h2 : (ℓ p) ^ 2 * ((planeGrad (φ n) p).2 - (du p).2) ^ 2 ≤
          M ^ 2 * ((planeGrad (φ n) p).2 - (du p).2) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      nlinarith [sq_nonneg (w.2 * (φ n p - u p) - ℓ p * ((planeGrad (φ n) p).2 - (du p).2))]
    · rw [((hφ n).zero_outside hp).1, ((hφ n).zero_outside hp).2,
        (hu.zero_outside p hp).1, (hu.zero_outside p hp).2]
      simp

private lemma l2_prod_l1_tendsto {α β : ℕ → Plane → ℝ} {a b : Plane → ℝ}
    (hαm : ∀ n, AEStronglyMeasurable (α n) volume)
    (hβm : ∀ n, AEStronglyMeasurable (β n) volume)
    (ham : AEStronglyMeasurable a volume) (hbm : AEStronglyMeasurable b volume)
    (hαi : ∀ n, Integrable (fun p => (α n p) ^ 2))
    (hβi : ∀ n, Integrable (fun p => (β n p) ^ 2))
    (hai : Integrable (fun p => (a p) ^ 2)) (hbi : Integrable (fun p => (b p) ^ 2))
    (hα_lim : Tendsto (fun n => ∫ p : Plane, (α n p - a p) ^ 2) atTop (𝓝 0))
    (hβ_lim : Tendsto (fun n => ∫ p : Plane, (β n p - b p) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p : Plane, |α n p * β n p - a p * b p|) atTop (𝓝 0) := by
  have sq_diff {f g : Plane → ℝ}
      (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
      (hf : Integrable (fun p => (f p) ^ 2)) (hg : Integrable (fun p => (g p) ^ 2)) :
      Integrable (fun p => (f p - g p) ^ 2) := by
    refine ((hf.const_mul 2).add (hg.const_mul 2)).mono' ((hfm.sub hgm).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f p + g p)]
  have hβ_norm_lim :
      Tendsto (fun n => 2 * (∫ p : Plane, (β n p - b p) ^ 2) + 2 * (∫ p : Plane, (b p) ^ 2))
        atTop (𝓝 (2 * ∫ p : Plane, (b p) ^ 2)) := by
    simpa using (hβ_lim.const_mul 2).add_const (2 * ∫ p : Plane, (b p) ^ 2)
  have hup :
      Tendsto (fun n =>
        Real.sqrt (∫ p : Plane, (α n p - a p) ^ 2) *
          Real.sqrt (2 * (∫ p : Plane, (β n p - b p) ^ 2) + 2 * (∫ p : Plane, (b p) ^ 2)) +
        Real.sqrt (∫ p : Plane, (a p) ^ 2) *
          Real.sqrt (∫ p : Plane, (β n p - b p) ^ 2)) atTop (𝓝 0) := by
    have hs1 : Tendsto (fun n => Real.sqrt (∫ p : Plane, (α n p - a p) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hα_lim
    have hs2 : Tendsto (fun n => Real.sqrt (∫ p : Plane, (β n p - b p) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hβ_lim
    have hsβ :
        Tendsto (fun n =>
          Real.sqrt (2 * (∫ p : Plane, (β n p - b p) ^ 2) + 2 * (∫ p : Plane, (b p) ^ 2)))
          atTop (𝓝 (Real.sqrt (2 * ∫ p : Plane, (b p) ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp hβ_norm_lim
    simpa using (hs1.mul hsβ).add (hs2.const_mul (Real.sqrt (∫ p : Plane, (a p) ^ 2)))
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) hup
  have hi_αa := sq_diff (hαm n) ham (hαi n) hai
  have hi_βb := sq_diff (hβm n) hbm (hβi n) hbi
  have hi_t1 : Integrable (fun p => |(α n p - a p) * β n p|) :=
    integrable_abs_mul_of_integrable_sq ((hαm n).sub ham) (hβm n) hi_αa (hβi n)
  have hi_t2 : Integrable (fun p => |a p * (β n p - b p)|) :=
    integrable_abs_mul_of_integrable_sq ham ((hβm n).sub hbm) hai hi_βb
  have hi_lhs : Integrable (fun p => |α n p * β n p - a p * b p|) :=
    ((integrable_mul_of_integrable_sq (hαm n) (hβm n) (hαi n) (hβi n)).sub
      (integrable_mul_of_integrable_sq ham hbm hai hbi)).abs
  have htri :
      ∫ p : Plane, |α n p * β n p - a p * b p| ≤
        (∫ p : Plane, |(α n p - a p) * β n p|) + (∫ p : Plane, |a p * (β n p - b p)|) := by
    rw [← integral_add hi_t1 hi_t2]
    refine integral_mono hi_lhs (hi_t1.add hi_t2) (fun p => ?_)
    have heq : α n p * β n p - a p * b p = (α n p - a p) * β n p + a p * (β n p - b p) := by ring
    rw [heq]
    exact abs_add_le _ _
  have hβ_le :
      ∫ p : Plane, (β n p) ^ 2 ≤
        2 * (∫ p : Plane, (β n p - b p) ^ 2) + 2 * (∫ p : Plane, (b p) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi_βb.const_mul 2) (hbi.const_mul 2)]
    refine integral_mono (hβi n) ((hi_βb.const_mul 2).add (hbi.const_mul 2)) (fun p => ?_)
    dsimp only
    nlinarith [sq_nonneg ((β n p - b p) - b p)]
  have hcs1 :
      ∫ p : Plane, |(α n p - a p) * β n p| ≤
        Real.sqrt (∫ p : Plane, (α n p - a p) ^ 2) *
          Real.sqrt (2 * (∫ p : Plane, (β n p - b p) ^ 2) + 2 * (∫ p : Plane, (b p) ^ 2)) := by
    rw [← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
    refine Real.le_sqrt_of_sq_le ?_
    exact (sq_integral_abs_mul_le ((hαm n).sub ham) (hβm n) hi_αa (hβi n)).trans
      (mul_le_mul_of_nonneg_left hβ_le (integral_nonneg (fun _ => sq_nonneg _)))
  have hcs2 :
      ∫ p : Plane, |a p * (β n p - b p)| ≤
        Real.sqrt (∫ p : Plane, (a p) ^ 2) * Real.sqrt (∫ p : Plane, (β n p - b p) ^ 2) := by
    rw [← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
    exact Real.le_sqrt_of_sq_le (sq_integral_abs_mul_le ham ((hβm n).sub hbm) hai hi_βb)
  linarith

/-- Lemma 2.3(b) (`lem:calculus`(b)): if `u, w ∈ H^1_0(Ω)`, then `u * w ∈ W^{1,1}_0(Ω)` with
weak gradient `u ∇w + w ∇u`. -/
theorem MemH1Zero.mul_memW11Zero {Ω : Set Plane} {u w : Plane → ℝ} {du dw : Plane → Plane}
    (hu : MemH1Zero Ω u du) (hw : MemH1Zero Ω w dw) :
    MemW11Zero Ω (fun p => u p * w p)
      (fun p => (u p * (dw p).1 + w p * (du p).1, u p * (dw p).2 + w p * (du p).2)) := by
  rcases hu.approx with ⟨φ, hφ, hvu, hgu1, hgu2⟩
  rcases hw.approx with ⟨χ, hχ, hvw, hgw1, hgw2⟩
  refine
    { integrable_val := hu.integrable_mul hw
      integrable_grad_fst :=
        (integrable_mul_of_integrable_sq hu.aestronglyMeasurable_val hw.aestronglyMeasurable_grad_fst
          hu.integrable_sq hw.integrable_grad_fst_sq).add
        (integrable_mul_of_integrable_sq hw.aestronglyMeasurable_val hu.aestronglyMeasurable_grad_fst
          hw.integrable_sq hu.integrable_grad_fst_sq)
      integrable_grad_snd :=
        (integrable_mul_of_integrable_sq hu.aestronglyMeasurable_val hw.aestronglyMeasurable_grad_snd
          hu.integrable_sq hw.integrable_grad_snd_sq).add
        (integrable_mul_of_integrable_sq hw.aestronglyMeasurable_val hu.aestronglyMeasurable_grad_snd
          hw.integrable_sq hu.integrable_grad_snd_sq)
      zero_outside := fun p hp => by
        obtain ⟨hu0, hdu0⟩ := hu.zero_outside p hp
        obtain ⟨hw0, hdw0⟩ := hw.zero_outside p hp
        simp [hu0, hw0, hdu0, hdw0]
      approx := ⟨fun n p => φ n p * χ n p, fun n => ?_, ?_, ?_, ?_⟩ }
  · refine ⟨(hφ n).1.mul (hχ n).1, (hφ n).2.1.mul_right, ?_⟩
    exact tsupport_mul_subset_left.trans (hφ n).2.2
  · exact l2_prod_l1_tendsto
      (fun n => (hφ n).1.continuous.aestronglyMeasurable)
      (fun n => (hχ n).1.continuous.aestronglyMeasurable)
      hu.aestronglyMeasurable_val hw.aestronglyMeasurable_val
      (fun n => (hφ n).integrable_sq) (fun n => (hχ n).integrable_sq)
      hu.integrable_sq hw.integrable_sq hvu hvw
  · have hl1 := l2_prod_l1_tendsto
      (fun n => (hφ n).1.continuous.aestronglyMeasurable)
      (fun n => ((hχ n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable)
      hu.aestronglyMeasurable_val hw.aestronglyMeasurable_grad_fst
      (fun n => (hφ n).integrable_sq) (fun n => (hχ n).integrable_fderiv_sq (1, 0))
      hu.integrable_sq hw.integrable_grad_fst_sq hvu hgw1
    have hl2 := l2_prod_l1_tendsto
      (fun n => (hχ n).1.continuous.aestronglyMeasurable)
      (fun n => ((hφ n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable)
      hw.aestronglyMeasurable_val hu.aestronglyMeasurable_grad_fst
      (fun n => (hχ n).integrable_sq) (fun n => (hφ n).integrable_fderiv_sq (1, 0))
      hw.integrable_sq hu.integrable_grad_fst_sq hvw hgu1
    have hup : Tendsto (fun n =>
        (∫ p : Plane, |φ n p * (planeGrad (χ n) p).1 - u p * (dw p).1|) +
        (∫ p : Plane, |χ n p * (planeGrad (φ n) p).1 - w p * (du p).1|)) atTop (𝓝 0) := by
      simpa [planeGrad] using hl1.add hl2
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) hup
    have hprod (p : Plane) :
        (planeGrad (fun q => φ n q * χ n q) p).1 =
          φ n p * (planeGrad (χ n) p).1 + χ n p * (planeGrad (φ n) p).1 := by
      change fderiv ℝ (φ n * χ n) p (1, 0) = _
      rw [fderiv_mul ((hφ n).1.differentiable one_ne_zero p) ((hχ n).1.differentiable one_ne_zero p)]
      simp [planeGrad, smul_eq_mul]
    have hi1 : Integrable (fun p => |φ n p * (planeGrad (χ n) p).1 - u p * (dw p).1|) :=
      ((integrable_mul_of_integrable_sq (hφ n).1.continuous.aestronglyMeasurable
        ((hχ n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable
        (hφ n).integrable_sq ((hχ n).integrable_fderiv_sq (1, 0))).sub
        (integrable_mul_of_integrable_sq hu.aestronglyMeasurable_val hw.aestronglyMeasurable_grad_fst
          hu.integrable_sq hw.integrable_grad_fst_sq)).abs
    have hi2 : Integrable (fun p => |χ n p * (planeGrad (φ n) p).1 - w p * (du p).1|) :=
      ((integrable_mul_of_integrable_sq (hχ n).1.continuous.aestronglyMeasurable
        ((hφ n).continuous_fderiv_apply (1, 0)).aestronglyMeasurable
        (hχ n).integrable_sq ((hφ n).integrable_fderiv_sq (1, 0))).sub
        (integrable_mul_of_integrable_sq hw.aestronglyMeasurable_val hu.aestronglyMeasurable_grad_fst
          hw.integrable_sq hu.integrable_grad_fst_sq)).abs
    have hilhs : Integrable (fun p =>
        |(planeGrad (fun q => φ n q * χ n q) p).1 - (u p * (dw p).1 + w p * (du p).1)|) := by
      refine (hi1.add hi2).mono'
        ((((((hφ n).1.mul (hχ n).1).continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable).sub
          ((hu.aestronglyMeasurable_val.mul hw.aestronglyMeasurable_grad_fst).add
            (hw.aestronglyMeasurable_val.mul hu.aestronglyMeasurable_grad_fst))).norm
        (ae_of_all _ (fun p => ?_))
      rw [Real.norm_eq_abs, abs_abs, hprod p]
      have heq :
          (φ n p * (planeGrad (χ n) p).1 + χ n p * (planeGrad (φ n) p).1) -
              (u p * (dw p).1 + w p * (du p).1) =
            (φ n p * (planeGrad (χ n) p).1 - u p * (dw p).1) +
              (χ n p * (planeGrad (φ n) p).1 - w p * (du p).1) := by ring
      rw [heq]
      exact abs_add_le _ _
    rw [← integral_add hi1 hi2]
    refine integral_mono hilhs (hi1.add hi2) (fun p => ?_)
    dsimp only
    rw [hprod p]
    have heq :
        (φ n p * (planeGrad (χ n) p).1 + χ n p * (planeGrad (φ n) p).1) -
            (u p * (dw p).1 + w p * (du p).1) =
          (φ n p * (planeGrad (χ n) p).1 - u p * (dw p).1) +
            (χ n p * (planeGrad (φ n) p).1 - w p * (du p).1) := by ring
    rw [heq]
    exact abs_add_le _ _
  · have hl1 := l2_prod_l1_tendsto
      (fun n => (hφ n).1.continuous.aestronglyMeasurable)
      (fun n => ((hχ n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable)
      hu.aestronglyMeasurable_val hw.aestronglyMeasurable_grad_snd
      (fun n => (hφ n).integrable_sq) (fun n => (hχ n).integrable_fderiv_sq (0, 1))
      hu.integrable_sq hw.integrable_grad_snd_sq hvu hgw2
    have hl2 := l2_prod_l1_tendsto
      (fun n => (hχ n).1.continuous.aestronglyMeasurable)
      (fun n => ((hφ n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable)
      hw.aestronglyMeasurable_val hu.aestronglyMeasurable_grad_snd
      (fun n => (hχ n).integrable_sq) (fun n => (hφ n).integrable_fderiv_sq (0, 1))
      hw.integrable_sq hu.integrable_grad_snd_sq hvw hgu2
    have hup : Tendsto (fun n =>
        (∫ p : Plane, |φ n p * (planeGrad (χ n) p).2 - u p * (dw p).2|) +
        (∫ p : Plane, |χ n p * (planeGrad (φ n) p).2 - w p * (du p).2|)) atTop (𝓝 0) := by
      simpa [planeGrad] using hl1.add hl2
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) hup
    have hprod (p : Plane) :
        (planeGrad (fun q => φ n q * χ n q) p).2 =
          φ n p * (planeGrad (χ n) p).2 + χ n p * (planeGrad (φ n) p).2 := by
      change fderiv ℝ (φ n * χ n) p (0, 1) = _
      rw [fderiv_mul ((hφ n).1.differentiable one_ne_zero p) ((hχ n).1.differentiable one_ne_zero p)]
      simp [planeGrad, smul_eq_mul]
    have hi1 : Integrable (fun p => |φ n p * (planeGrad (χ n) p).2 - u p * (dw p).2|) :=
      ((integrable_mul_of_integrable_sq (hφ n).1.continuous.aestronglyMeasurable
        ((hχ n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable
        (hφ n).integrable_sq ((hχ n).integrable_fderiv_sq (0, 1))).sub
        (integrable_mul_of_integrable_sq hu.aestronglyMeasurable_val hw.aestronglyMeasurable_grad_snd
          hu.integrable_sq hw.integrable_grad_snd_sq)).abs
    have hi2 : Integrable (fun p => |χ n p * (planeGrad (φ n) p).2 - w p * (du p).2|) :=
      ((integrable_mul_of_integrable_sq (hχ n).1.continuous.aestronglyMeasurable
        ((hφ n).continuous_fderiv_apply (0, 1)).aestronglyMeasurable
        (hχ n).integrable_sq ((hφ n).integrable_fderiv_sq (0, 1))).sub
        (integrable_mul_of_integrable_sq hw.aestronglyMeasurable_val hu.aestronglyMeasurable_grad_snd
          hw.integrable_sq hu.integrable_grad_snd_sq)).abs
    have hilhs : Integrable (fun p =>
        |(planeGrad (fun q => φ n q * χ n q) p).2 - (u p * (dw p).2 + w p * (du p).2)|) := by
      refine (hi1.add hi2).mono'
        ((((((hφ n).1.mul (hχ n).1).continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable).sub
          ((hu.aestronglyMeasurable_val.mul hw.aestronglyMeasurable_grad_snd).add
            (hw.aestronglyMeasurable_val.mul hu.aestronglyMeasurable_grad_snd))).norm
        (ae_of_all _ (fun p => ?_))
      rw [Real.norm_eq_abs, abs_abs, hprod p]
      have heq :
          (φ n p * (planeGrad (χ n) p).2 + χ n p * (planeGrad (φ n) p).2) -
              (u p * (dw p).2 + w p * (du p).2) =
            (φ n p * (planeGrad (χ n) p).2 - u p * (dw p).2) +
              (χ n p * (planeGrad (φ n) p).2 - w p * (du p).2) := by ring
      rw [heq]
      exact abs_add_le _ _
    rw [← integral_add hi1 hi2]
    refine integral_mono hilhs (hi1.add hi2) (fun p => ?_)
    dsimp only
    rw [hprod p]
    have heq :
        (φ n p * (planeGrad (χ n) p).2 + χ n p * (planeGrad (φ n) p).2) -
            (u p * (dw p).2 + w p * (du p).2) =
          (φ n p * (planeGrad (χ n) p).2 - u p * (dw p).2) +
            (χ n p * (planeGrad (φ n) p).2 - w p * (du p).2) := by ring
    rw [heq]
    exact abs_add_le _ _

/-! ### Truncated $C^1$ power $\Phi$ and Lemma 2.3(c) (`u ^ s ∈ H^1_0(Ω)` for `s > 1`) -/

/-- Globally Lipschitz $C^1(\mathbb{R})$ truncated power $\Phi$ from `main.tex` Lemma 2.3(c). -/
def truncPower (M s t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ M + 1 then t ^ s
  else (M + 1) ^ s + s * (M + 1) ^ (s - 1) * (t - (M + 1))

/-- Derivative $\Phi'$ of `truncPower M s`. -/
def truncPowerDeriv (M s t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ M + 1 then s * t ^ (s - 1)
  else s * (M + 1) ^ (s - 1)

lemma truncPower_zero (M s : ℝ) : truncPower M s 0 = 0 := by
  simp [truncPower]

lemma truncPower_eq_rpow_on_Icc {M s t : ℝ} (hs : 1 < s) (ht0 : 0 ≤ t) (htM : t ≤ M + 1) :
    truncPower M s t = t ^ s := by
  unfold truncPower
  split_ifs with h1
  · have ht : t = 0 := le_antisymm h1 ht0
    subst ht
    exact (Real.zero_rpow (by linarith)).symm
  · rfl

lemma truncPowerDeriv_eq_rpow_on_Icc {M s t : ℝ} (hs : 1 < s) (ht0 : 0 ≤ t) (htM : t ≤ M + 1) :
    truncPowerDeriv M s t = s * t ^ (s - 1) := by
  unfold truncPowerDeriv
  split_ifs with h1
  · have ht : t = 0 := le_antisymm h1 ht0
    subst ht
    rw [Real.zero_rpow (by linarith), mul_zero]
  · rfl

lemma truncPowerDeriv_bounds {M s : ℝ} (hM : 0 ≤ M) (hs : 1 < s) (t : ℝ) :
    0 ≤ truncPowerDeriv M s t ∧ truncPowerDeriv M s t ≤ s * (M + 1) ^ (s - 1) := by
  unfold truncPowerDeriv
  split_ifs with h1 h2
  · exact ⟨le_rfl, mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)⟩
  · push Not at h1
    refine ⟨mul_nonneg (by linarith) (Real.rpow_nonneg h1.le _), ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1.le h2 (by linarith)) (by linarith)
  · exact ⟨mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _), le_rfl⟩

lemma continuous_truncPowerDeriv {M s : ℝ} (hM : 0 ≤ M) (hs : 1 < s) :
    Continuous (truncPowerDeriv M s) := by
  have h1 : Continuous (fun t : ℝ => if t ≤ 0 then (0 : ℝ) else s * t ^ (s - 1)) := by
    refine Continuous.if_le continuous_const
      (continuous_const.mul (Real.continuous_rpow_const (by linarith))) continuous_id
      continuous_const (fun t ht => ?_)
    subst ht
    rw [Real.zero_rpow (by linarith), mul_zero]
  have heq :
      truncPowerDeriv M s =
        fun t : ℝ => if t ≤ M + 1 then (if t ≤ 0 then (0 : ℝ) else s * t ^ (s - 1))
          else s * (M + 1) ^ (s - 1) := by
    ext t
    unfold truncPowerDeriv
    split_ifs with ha hb <;> first | rfl | linarith
  rw [heq]
  refine Continuous.if_le h1 continuous_const continuous_id continuous_const (fun t ht => ?_)
  subst ht
  have hpos : ¬ (M + 1 ≤ (0 : ℝ)) := by linarith
  simp [hpos]

lemma hasDerivAt_truncPower {M s : ℝ} (hM : 0 ≤ M) (hs : 1 < s) (t : ℝ) :
    HasDerivAt (truncPower M s) (truncPowerDeriv M s t) t := by
  have haff_deriv (x : ℝ) :
      HasDerivAt (fun τ : ℝ => (M + 1) ^ s + s * (M + 1) ^ (s - 1) * (τ - (M + 1)))
        (s * (M + 1) ^ (s - 1)) x := by
    have h1 : HasDerivAt (fun τ : ℝ => τ - (M + 1)) 1 x := (hasDerivAt_id x).sub_const (M + 1)
    have h2 := (h1.const_mul (s * (M + 1) ^ (s - 1))).const_add ((M + 1) ^ s)
    simpa using h2
  by_cases ht_neg : t < 0
  · have hev : truncPower M s =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht_neg] with x hx
      simp [truncPower, hx.out.le]
    have hd : truncPowerDeriv M s t = 0 := by
      simp [truncPowerDeriv, ht_neg.le]
    rw [hd]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  push Not at ht_neg
  rcases eq_or_lt_of_le ht_neg with rfl | ht_pos
  · have hd0 : truncPowerDeriv M s 0 = 0 := by simp [truncPowerDeriv]
    rw [hd0]
    have hleft : HasDerivWithinAt (truncPower M s) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun x hx => ?_) (truncPower_zero M s)
      have hxle : x ≤ 0 := hx
      simp [truncPower, hxle]
    have hright : HasDerivWithinAt (truncPower M s) 0 (Icc 0 (M + 1)) 0 := by
      have hr : HasDerivAt (fun x : ℝ => x ^ s) (s * (0 : ℝ) ^ (s - 1)) 0 :=
        Real.hasDerivAt_rpow_const (Or.inr hs.le)
      rw [Real.zero_rpow (by linarith), mul_zero] at hr
      refine hr.hasDerivWithinAt.congr (fun x hx => truncPower_eq_rpow_on_Icc hs hx.1 hx.2) ?_
      rw [truncPower_zero, Real.zero_rpow (by linarith)]
    have hunion : Iic (0 : ℝ) ∪ Icc 0 (M + 1) = Iic (M + 1) := by
      ext x
      simp only [mem_union, mem_Iic, mem_Icc]
      constructor
      · rintro (hx | ⟨_, hx⟩) <;> linarith
      · intro hx
        rcases le_total x 0 with hx0 | hx0
        · exact Or.inl hx0
        · exact Or.inr ⟨hx0, hx⟩
    have hcomb := hleft.union hright
    rw [hunion] at hcomb
    exact hcomb.hasDerivAt (Iic_mem_nhds (by linarith))
  · by_cases ht_lt : t < M + 1
    · have hev : truncPower M s =ᶠ[𝓝 t] fun x => x ^ s := by
        filter_upwards [Ioo_mem_nhds ht_pos ht_lt] with x hx
        exact truncPower_eq_rpow_on_Icc hs hx.1.le hx.2.le
      rw [truncPowerDeriv_eq_rpow_on_Icc hs ht_pos.le ht_lt.le]
      exact (Real.hasDerivAt_rpow_const (Or.inr hs.le)).congr_of_eventuallyEq hev
    push Not at ht_lt
    rcases eq_or_lt_of_le ht_lt with rfl | ht_gt
    · have hdM : truncPowerDeriv M s (M + 1) = s * (M + 1) ^ (s - 1) :=
        truncPowerDeriv_eq_rpow_on_Icc hs (by linarith) le_rfl
      rw [hdM]
      have hleft :
          HasDerivWithinAt (truncPower M s) (s * (M + 1) ^ (s - 1)) (Icc 0 (M + 1)) (M + 1) := by
        refine (Real.hasDerivAt_rpow_const (Or.inr hs.le)).hasDerivWithinAt.congr
          (fun x hx => truncPower_eq_rpow_on_Icc hs hx.1 hx.2)
          (truncPower_eq_rpow_on_Icc hs (by linarith) le_rfl)
      have hright :
          HasDerivWithinAt (truncPower M s) (s * (M + 1) ^ (s - 1)) (Ici (M + 1)) (M + 1) := by
        refine (haff_deriv (M + 1)).hasDerivWithinAt.congr (fun x hx => ?_) ?_
        · rcases eq_or_lt_of_le hx.out with rfl | hxgt
          · rw [truncPower_eq_rpow_on_Icc hs (by linarith) le_rfl]
            ring
          · have hnot0 : ¬ (x ≤ 0) := by linarith
            have hnotM : ¬ (x ≤ M + 1) := by linarith
            simp [truncPower, hnot0, hnotM]
        · rw [truncPower_eq_rpow_on_Icc hs (by linarith) le_rfl]
          ring
      have hunion : Icc (0 : ℝ) (M + 1) ∪ Ici (M + 1) = Ici 0 := by
        ext x
        simp only [mem_union, mem_Icc, mem_Ici]
        constructor
        · rintro (⟨hx, _⟩ | hx) <;> linarith
        · intro hx
          rcases le_total x (M + 1) with hxM | hxM
          · exact Or.inl ⟨hx, hxM⟩
          · exact Or.inr hxM
      have hcomb := hleft.union hright
      rw [hunion] at hcomb
      exact hcomb.hasDerivAt (Ici_mem_nhds (by linarith))
    · have hev :
          truncPower M s =ᶠ[𝓝 t]
            fun τ : ℝ => (M + 1) ^ s + s * (M + 1) ^ (s - 1) * (τ - (M + 1)) := by
        filter_upwards [Ioi_mem_nhds ht_gt] with x hx
        have hnot0 : ¬ (x ≤ 0) := by linarith [hx.out]
        have hnotM : ¬ (x ≤ M + 1) := by linarith [hx.out]
        simp [truncPower, hnot0, hnotM]
      have hd : truncPowerDeriv M s t = s * (M + 1) ^ (s - 1) := by
        have hnot0 : ¬ (t ≤ 0) := by linarith
        have hnotM : ¬ (t ≤ M + 1) := by linarith
        simp [truncPowerDeriv, hnot0, hnotM]
      rw [hd]
      exact (haff_deriv t).congr_of_eventuallyEq hev

lemma contDiff_truncPower {M s : ℝ} (hM : 0 ≤ M) (hs : 1 < s) :
    ContDiff ℝ 1 (truncPower M s) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_truncPower hM hs t).differentiableAt, ?_⟩
  have hderiv_eq : deriv (truncPower M s) = truncPowerDeriv M s := by
    ext t
    exact (hasDerivAt_truncPower hM hs t).deriv
  rw [hderiv_eq]
  exact continuous_truncPowerDeriv hM hs

lemma abs_truncPower_sub_le {M s : ℝ} (hM : 0 ≤ M) (hs : 1 < s) (a b : ℝ) :
    |truncPower M s a - truncPower M s b| ≤ (s * (M + 1) ^ (s - 1)) * |a - b| := by
  have hd : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (truncPower M s) (truncPowerDeriv M s x) univ x :=
    fun x _ => (hasDerivAt_truncPower hM hs x).hasDerivWithinAt
  have hbnd : ∀ x ∈ (univ : Set ℝ), ‖truncPowerDeriv M s x‖ ≤ s * (M + 1) ^ (s - 1) := by
    intro x _
    obtain ⟨h0, h1⟩ := truncPowerDeriv_bounds hM hs x
    rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbnd (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using hmvt

private lemma exists_subseq_ae_of_l2_tendsto {φ : ℕ → Plane → ℝ} {u : Plane → ℝ}
    (_hφm : ∀ n, AEStronglyMeasurable (φ n) volume)
    (_hum : AEStronglyMeasurable u volume)
    (hdiff_int : ∀ n, Integrable (fun p => (φ n p - u p) ^ 2))
    (hlim : Tendsto (fun n => ∫ p : Plane, (φ n p - u p) ^ 2) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ p ∂volume, Tendsto (fun k => φ (ns k) p) atTop (𝓝 (u p)) := by
  have hmeas : TendstoInMeasure volume φ atTop u := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hreal :
        Tendsto (fun n => volume.real {p : Plane | ε ^ 2 ≤ (φ n p - u p) ^ 2}) atTop (𝓝 0) := by
      have hup :
          Tendsto (fun n => (ε ^ 2)⁻¹ * ∫ p : Plane, (φ n p - u p) ^ 2) atTop (𝓝 0) := by
        simpa using hlim.const_mul (ε ^ 2)⁻¹
      refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_) hup
      have hmarkov :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (hdiff_int n) (ε ^ 2)
      exact (le_div_iff₀' hε2).mpr hmarkov |>.trans_eq (by ring)
    have hfin (n : ℕ) : volume {p : Plane | ε ^ 2 ≤ (φ n p - u p) ^ 2} ≠ ⊤ := by
      intro htop
      have hle :
          ENNReal.ofReal (ε ^ 2) * volume {p : Plane | ε ^ 2 ≤ (φ n p - u p) ^ 2} ≤
            ∫⁻ p : Plane, ‖(φ n p - u p) ^ 2‖ₑ := by
        have hsub :
            {p : Plane | ε ^ 2 ≤ (φ n p - u p) ^ 2} ⊆
              {p : Plane | ENNReal.ofReal (ε ^ 2) ≤ ‖(φ n p - u p) ^ 2‖ₑ} := by
          intro p hp
          simp only [mem_ofPred_eq] at hp ⊢
          rw [Real.enorm_eq_ofReal (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hp
        exact (mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal (ε ^ 2))).trans
          (mul_meas_ge_le_lintegral₀ (hdiff_int n).1.enorm (ENNReal.ofReal (ε ^ 2)))
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε2).ne'] at hle
      exact (top_le_iff.mp hle |> (hdiff_int n).2.ne)
    have henn :
        Tendsto (fun n => volume {p : Plane | ε ^ 2 ≤ (φ n p - u p) ^ 2}) atTop (𝓝 0) := by
      have hcoe := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      simp only [ENNReal.ofReal_zero] at hcoe
      refine hcoe.congr (fun n => ?_)
      simp [Measure.real, ENNReal.ofReal_toReal (hfin n)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henn
      (fun _ => zero_le) (fun n => measure_mono (fun p hp => ?_))
    simp only [mem_ofPred_eq, Real.norm_eq_abs] at hp ⊢
    have h1 := pow_le_pow_left₀ hε.le hp 2
    rwa [sq_abs] at h1
  exact hmeas.exists_seq_tendsto_ae

/-- Lemma 2.3(c) (`lem:calculus`(c)): if `u ∈ H^1_0(Ω)` satisfies `0 ≤ u(p) ≤ M` everywhere and
`1 < s`, then `u ^ s ∈ H^1_0(Ω)` with weak gradient `s u ^ (s - 1) ∇u`. -/
theorem MemH1Zero.rpow_of_nonneg_bdd {Ω : Set Plane} {u : Plane → ℝ} {du : Plane → Plane}
    (hu : MemH1Zero Ω u du) {M s : ℝ} (hM : 0 ≤ M) (hs : 1 < s)
    (hu0 : ∀ p, 0 ≤ u p) (huM : ∀ p, u p ≤ M) :
    MemH1Zero Ω (fun p => (u p) ^ s)
      (fun p => (s * (u p) ^ (s - 1) * (du p).1, s * (u p) ^ (s - 1) * (du p).2)) := by
  let Φ : ℝ → ℝ := truncPower M s
  let Φ' : ℝ → ℝ := truncPowerDeriv M s
  let L : ℝ := s * (M + 1) ^ (s - 1)
  have hL0 : 0 ≤ L := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  have hΦ_c1 : ContDiff ℝ 1 Φ := contDiff_truncPower hM hs
  have hΦ'_cont : Continuous Φ' := continuous_truncPowerDeriv hM hs
  have hΦ_eq_u (p : Plane) : Φ (u p) = (u p) ^ s :=
    truncPower_eq_rpow_on_Icc hs (hu0 p) ((huM p).trans (by linarith))
  have hΦ'_eq_u (p : Plane) : Φ' (u p) = s * (u p) ^ (s - 1) :=
    truncPowerDeriv_eq_rpow_on_Icc hs (hu0 p) ((huM p).trans (by linarith))
  have hval_asm : AEStronglyMeasurable (fun p => (u p) ^ s) volume := by
    have heq : (fun p => (u p) ^ s) = Φ ∘ u := funext (fun p => (hΦ_eq_u p).symm)
    rw [heq]
    exact hΦ_c1.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable_val
  have hderiv_u_asm : AEStronglyMeasurable (fun p => s * (u p) ^ (s - 1)) volume := by
    have heq : (fun p => s * (u p) ^ (s - 1)) = Φ' ∘ u := funext (fun p => (hΦ'_eq_u p).symm)
    rw [heq]
    exact hΦ'_cont.comp_aestronglyMeasurable hu.aestronglyMeasurable_val
  have hint_val_sq : Integrable (fun p => ((u p) ^ s) ^ 2) := by
    refine (hu.integrable_sq.const_mul (L ^ 2)).mono' (hval_asm.pow 2) (ae_of_all _ (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hΦ_eq_u p]
    have hlip := abs_truncPower_sub_le hM hs (u p) 0
    rw [truncPower_zero, sub_zero, sub_zero, abs_of_nonneg (hu0 p)] at hlip
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  have hint_g1_sq : Integrable (fun p => (s * (u p) ^ (s - 1) * (du p).1) ^ 2) := by
    refine (hu.integrable_grad_fst_sq.const_mul (L ^ 2)).mono'
      ((hderiv_u_asm.mul hu.aestronglyMeasurable_grad_fst).pow 2) (ae_of_all _ (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hΦ'_eq_u p, mul_pow]
    obtain ⟨hb0, hb1⟩ := truncPowerDeriv_bounds hM hs (u p)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 hb1 2) (sq_nonneg _)
  have hint_g2_sq : Integrable (fun p => (s * (u p) ^ (s - 1) * (du p).2) ^ 2) := by
    refine (hu.integrable_grad_snd_sq.const_mul (L ^ 2)).mono'
      ((hderiv_u_asm.mul hu.aestronglyMeasurable_grad_snd).pow 2) (ae_of_all _ (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hΦ'_eq_u p, mul_pow]
    obtain ⟨hb0, hb1⟩ := truncPowerDeriv_bounds hM hs (u p)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 hb1 2) (sq_nonneg _)
  rcases hu.approx with ⟨φ, hφ, hv, hg1, hg2⟩
  have sq_diff {f g : Plane → ℝ}
      (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
      (hf : Integrable (fun p => (f p) ^ 2)) (hg : Integrable (fun p => (g p) ^ 2)) :
      Integrable (fun p => (f p - g p) ^ 2) := by
    refine ((hf.const_mul 2).add (hg.const_mul 2)).mono' ((hfm.sub hgm).pow 2)
      (ae_of_all _ (fun p => ?_))
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f p + g p)]
  obtain ⟨ns, hns_mono, hae_conv⟩ := exists_subseq_ae_of_l2_tendsto
    (fun n => (hφ n).1.continuous.aestronglyMeasurable) hu.aestronglyMeasurable_val
    (fun n => sq_diff (hφ n).1.continuous.aestronglyMeasurable hu.aestronglyMeasurable_val
      (hφ n).integrable_sq hu.integrable_sq) hv
  have hns_top : Tendsto ns atTop atTop := hns_mono.tendsto_atTop
  let ψ : ℕ → Plane → ℝ := fun k p => Φ (φ (ns k) p)
  have hψ_test (k : ℕ) : IsTestFunction Ω (ψ k) := by
    refine ⟨hΦ_c1.comp (hφ (ns k)).1, ?_, ?_⟩
    · exact (hφ (ns k)).2.1.comp_left (truncPower_zero M s)
    · refine (closure_mono (fun p hp => ?_)).trans (hφ (ns k)).2.2
      rw [Function.mem_support] at hp ⊢
      intro h0
      exact hp (by simp [ψ, Φ, h0, truncPower_zero])
  have hψ_grad (k : ℕ) (p v : Plane) :
      fderiv ℝ (ψ k) p v = Φ' (φ (ns k) p) * fderiv ℝ (φ (ns k)) p v := by
    have hdΦ : HasFDerivAt Φ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Φ' (φ (ns k) p)))
        (φ (ns k) p) := (hasDerivAt_truncPower hM hs (φ (ns k) p)).hasFDerivAt
    have hdφ : HasFDerivAt (φ (ns k)) (fderiv ℝ (φ (ns k)) p) p :=
      ((hφ (ns k)).1.differentiable one_ne_zero p).hasFDerivAt
    change fderiv ℝ (Φ ∘ φ (ns k)) p v = _
    rw [(hdΦ.comp p hdφ).fderiv]
    simp [mul_comm]
  refine
    { aestronglyMeasurable_val := hval_asm
      aestronglyMeasurable_grad_fst := hderiv_u_asm.mul hu.aestronglyMeasurable_grad_fst
      aestronglyMeasurable_grad_snd := hderiv_u_asm.mul hu.aestronglyMeasurable_grad_snd
      integrable_sq := hint_val_sq
      integrable_grad_fst_sq := hint_g1_sq
      integrable_grad_snd_sq := hint_g2_sq
      zero_outside := fun p hp => by
        obtain ⟨hu_out, hdu_out⟩ := hu.zero_outside p hp
        simp [hu_out, hdu_out, Real.zero_rpow (by linarith : s ≠ 0)]
      approx := ⟨ψ, hψ_test, ?_, ?_, ?_⟩ }
  · have hup : Tendsto (fun k => L ^ 2 * ∫ p : Plane, (φ (ns k) p - u p) ^ 2) atTop (𝓝 0) := by
      simpa using (hv.comp hns_top).const_mul (L ^ 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hup
    have hiu := sq_diff (hφ (ns k)).1.continuous.aestronglyMeasurable hu.aestronglyMeasurable_val
      (hφ (ns k)).integrable_sq hu.integrable_sq
    have hiψ := sq_diff (hψ_test k).1.continuous.aestronglyMeasurable hval_asm
      (hψ_test k).integrable_sq hint_val_sq
    rw [← integral_const_mul]
    refine integral_mono hiψ (hiu.const_mul (L ^ 2)) (fun p => ?_)
    dsimp only [ψ]
    rw [← hΦ_eq_u p]
    have hlip := abs_truncPower_sub_le hM hs (φ (ns k) p) (u p)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rwa [sq_abs, mul_pow, sq_abs] at hsq
  · have hdct :
        Tendsto (fun k => ∫ p : Plane, (Φ' (φ (ns k) p) - Φ' (u p)) ^ 2 * ((du p).1) ^ 2)
          atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ p : Plane, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (fun p => (2 * L) ^ 2 * ((du p).1) ^ 2)
        (fun k => (((hΦ'_cont.comp (hφ (ns k)).1.continuous).aestronglyMeasurable.sub
          (hΦ'_cont.comp_aestronglyMeasurable hu.aestronglyMeasurable_val)).pow 2).mul
          (hu.aestronglyMeasurable_grad_fst.pow 2))
        (hu.integrable_grad_fst_sq.const_mul ((2 * L) ^ 2))
        (fun k => ae_of_all _ (fun p => ?_))
        (?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        obtain ⟨ha0, ha1⟩ := truncPowerDeriv_bounds hM hs (φ (ns k) p)
        obtain ⟨hb0, hb1⟩ := truncPowerDeriv_bounds hM hs (u p)
        have hsub : |Φ' (φ (ns k) p) - Φ' (u p)| ≤ 2 * L := by
          calc
            |Φ' (φ (ns k) p) - Φ' (u p)| ≤ |Φ' (φ (ns k) p)| + |Φ' (u p)| := abs_sub _ _
            _ = Φ' (φ (ns k) p) + Φ' (u p) := by rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
            _ ≤ L + L := add_le_add ha1 hb1
            _ = 2 * L := by ring
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
        rw [sq_abs] at hsq
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · filter_upwards [hae_conv] with p hp
        have hc : Tendsto (fun k => Φ' (φ (ns k) p)) atTop (𝓝 (Φ' (u p))) :=
          (hΦ'_cont.tendsto (u p)).comp hp
        simpa using ((hc.sub_const (Φ' (u p))).pow 2).mul_const (((du p).1) ^ 2)
    have hup :
        Tendsto (fun k =>
          2 * L ^ 2 * (∫ p : Plane, ((planeGrad (φ (ns k)) p).1 - (du p).1) ^ 2) +
          2 * (∫ p : Plane, (Φ' (φ (ns k) p) - Φ' (u p)) ^ 2 * ((du p).1) ^ 2)) atTop (𝓝 0) := by
      simpa using ((hg1.comp hns_top).const_mul (2 * L ^ 2)).add (hdct.const_mul 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hup
    have hig : Integrable (fun p => ((planeGrad (φ (ns k)) p).1 - (du p).1) ^ 2) := sq_diff ((hφ (ns k)).continuous_fderiv_apply (1, 0)).aestronglyMeasurable
      hu.aestronglyMeasurable_grad_fst ((hφ (ns k)).integrable_fderiv_sq (1, 0))
      hu.integrable_grad_fst_sq
    have hidct : Integrable (fun p => (Φ' (φ (ns k) p) - Φ' (u p)) ^ 2 * ((du p).1) ^ 2) := by
      refine (hu.integrable_grad_fst_sq.const_mul ((2 * L) ^ 2)).mono'
        ((((hΦ'_cont.comp (hφ (ns k)).1.continuous).aestronglyMeasurable.sub
          (hΦ'_cont.comp_aestronglyMeasurable hu.aestronglyMeasurable_val)).pow 2).mul
          (hu.aestronglyMeasurable_grad_fst.pow 2))
        (ae_of_all _ (fun p => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      obtain ⟨ha0, ha1⟩ := truncPowerDeriv_bounds hM hs (φ (ns k) p)
      obtain ⟨hb0, hb1⟩ := truncPowerDeriv_bounds hM hs (u p)
      have hsub : |Φ' (φ (ns k) p) - Φ' (u p)| ≤ 2 * L := by
        calc
          |Φ' (φ (ns k) p) - Φ' (u p)| ≤ |Φ' (φ (ns k) p)| + |Φ' (u p)| := abs_sub _ _
          _ = Φ' (φ (ns k) p) + Φ' (u p) := by rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
          _ ≤ 2 * L := by linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
      rw [sq_abs] at hsq
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hilhs := sq_diff ((hψ_test k).continuous_fderiv_apply (1, 0)).aestronglyMeasurable
      (hderiv_u_asm.mul hu.aestronglyMeasurable_grad_fst)
      ((hψ_test k).integrable_fderiv_sq (1, 0)) hint_g1_sq
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hig.const_mul (2 * L ^ 2)) (hidct.const_mul 2)]
    refine integral_mono hilhs ((hig.const_mul (2 * L ^ 2)).add (hidct.const_mul 2)) (fun p => ?_)
    dsimp only
    change (fderiv ℝ (ψ k) p (1, 0) - s * (u p) ^ (s - 1) * (du p).1) ^ 2 ≤ _
    rw [hψ_grad k p (1, 0), ← hΦ'_eq_u p]
    obtain ⟨ha0, ha1⟩ := truncPowerDeriv_bounds hM hs (φ (ns k) p)
    have hsqL : (Φ' (φ (ns k) p)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ ha0 ha1 2
    have hmul :
        (Φ' (φ (ns k) p)) ^ 2 * ((planeGrad (φ (ns k)) p).1 - (du p).1) ^ 2 ≤
          L ^ 2 * ((planeGrad (φ (ns k)) p).1 - (du p).1) ^ 2 :=
      mul_le_mul_of_nonneg_right hsqL (sq_nonneg _)
    change (Φ' (φ (ns k) p) * (planeGrad (φ (ns k)) p).1 - Φ' (u p) * (du p).1) ^ 2 ≤ _
    nlinarith [sq_nonneg (Φ' (φ (ns k) p) * ((planeGrad (φ (ns k)) p).1 - (du p).1) -
      (Φ' (φ (ns k) p) - Φ' (u p)) * (du p).1)]
  · have hdct :
        Tendsto (fun k => ∫ p : Plane, (Φ' (φ (ns k) p) - Φ' (u p)) ^ 2 * ((du p).2) ^ 2)
          atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ p : Plane, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (fun p => (2 * L) ^ 2 * ((du p).2) ^ 2)
        (fun k => (((hΦ'_cont.comp (hφ (ns k)).1.continuous).aestronglyMeasurable.sub
          (hΦ'_cont.comp_aestronglyMeasurable hu.aestronglyMeasurable_val)).pow 2).mul
          (hu.aestronglyMeasurable_grad_snd.pow 2))
        (hu.integrable_grad_snd_sq.const_mul ((2 * L) ^ 2))
        (fun k => ae_of_all _ (fun p => ?_))
        (?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        obtain ⟨ha0, ha1⟩ := truncPowerDeriv_bounds hM hs (φ (ns k) p)
        obtain ⟨hb0, hb1⟩ := truncPowerDeriv_bounds hM hs (u p)
        have hsub : |Φ' (φ (ns k) p) - Φ' (u p)| ≤ 2 * L := by
          calc
            |Φ' (φ (ns k) p) - Φ' (u p)| ≤ |Φ' (φ (ns k) p)| + |Φ' (u p)| := abs_sub _ _
            _ = Φ' (φ (ns k) p) + Φ' (u p) := by rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
            _ ≤ 2 * L := by linarith
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
        rw [sq_abs] at hsq
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · filter_upwards [hae_conv] with p hp
        have hc : Tendsto (fun k => Φ' (φ (ns k) p)) atTop (𝓝 (Φ' (u p))) :=
          (hΦ'_cont.tendsto (u p)).comp hp
        simpa using ((hc.sub_const (Φ' (u p))).pow 2).mul_const (((du p).2) ^ 2)
    have hup :
        Tendsto (fun k =>
          2 * L ^ 2 * (∫ p : Plane, ((planeGrad (φ (ns k)) p).2 - (du p).2) ^ 2) +
          2 * (∫ p : Plane, (Φ' (φ (ns k) p) - Φ' (u p)) ^ 2 * ((du p).2) ^ 2)) atTop (𝓝 0) := by
      simpa using ((hg2.comp hns_top).const_mul (2 * L ^ 2)).add (hdct.const_mul 2)
    refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hup
    have hig : Integrable (fun p => ((planeGrad (φ (ns k)) p).2 - (du p).2) ^ 2) := sq_diff ((hφ (ns k)).continuous_fderiv_apply (0, 1)).aestronglyMeasurable
      hu.aestronglyMeasurable_grad_snd ((hφ (ns k)).integrable_fderiv_sq (0, 1))
      hu.integrable_grad_snd_sq
    have hidct : Integrable (fun p => (Φ' (φ (ns k) p) - Φ' (u p)) ^ 2 * ((du p).2) ^ 2) := by
      refine (hu.integrable_grad_snd_sq.const_mul ((2 * L) ^ 2)).mono'
        ((((hΦ'_cont.comp (hφ (ns k)).1.continuous).aestronglyMeasurable.sub
          (hΦ'_cont.comp_aestronglyMeasurable hu.aestronglyMeasurable_val)).pow 2).mul
          (hu.aestronglyMeasurable_grad_snd.pow 2))
        (ae_of_all _ (fun p => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      obtain ⟨ha0, ha1⟩ := truncPowerDeriv_bounds hM hs (φ (ns k) p)
      obtain ⟨hb0, hb1⟩ := truncPowerDeriv_bounds hM hs (u p)
      have hsub : |Φ' (φ (ns k) p) - Φ' (u p)| ≤ 2 * L := by
        calc
          |Φ' (φ (ns k) p) - Φ' (u p)| ≤ |Φ' (φ (ns k) p)| + |Φ' (u p)| := abs_sub _ _
          _ = Φ' (φ (ns k) p) + Φ' (u p) := by rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
          _ ≤ 2 * L := by linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
      rw [sq_abs] at hsq
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hilhs := sq_diff ((hψ_test k).continuous_fderiv_apply (0, 1)).aestronglyMeasurable
      (hderiv_u_asm.mul hu.aestronglyMeasurable_grad_snd)
      ((hψ_test k).integrable_fderiv_sq (0, 1)) hint_g2_sq
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hig.const_mul (2 * L ^ 2)) (hidct.const_mul 2)]
    refine integral_mono hilhs ((hig.const_mul (2 * L ^ 2)).add (hidct.const_mul 2)) (fun p => ?_)
    dsimp only
    change (fderiv ℝ (ψ k) p (0, 1) - s * (u p) ^ (s - 1) * (du p).2) ^ 2 ≤ _
    rw [hψ_grad k p (0, 1), ← hΦ'_eq_u p]
    obtain ⟨ha0, ha1⟩ := truncPowerDeriv_bounds hM hs (φ (ns k) p)
    have hsqL : (Φ' (φ (ns k) p)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ ha0 ha1 2
    have hmul :
        (Φ' (φ (ns k) p)) ^ 2 * ((planeGrad (φ (ns k)) p).2 - (du p).2) ^ 2 ≤
          L ^ 2 * ((planeGrad (φ (ns k)) p).2 - (du p).2) ^ 2 :=
      mul_le_mul_of_nonneg_right hsqL (sq_nonneg _)
    change (Φ' (φ (ns k) p) * (planeGrad (φ (ns k)) p).2 - Φ' (u p) * (du p).2) ^ 2 ≤ _
    nlinarith [sq_nonneg (Φ' (φ (ns k) p) * ((planeGrad (φ (ns k)) p).2 - (du p).2) -
      (Φ' (φ (ns k) p) - Φ' (u p)) * (du p).2)]

end

end TruthMines.DirichletEigenvalueRatioBounds
