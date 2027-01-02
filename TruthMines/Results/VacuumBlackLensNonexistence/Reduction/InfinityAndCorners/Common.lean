module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.RegularOrbitGram
public import TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics.AsymptoticClosure
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.GlobalBijection
public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.ChartData
public import TruthMines.Core.Geometry.Lorentzian.CausalChartCone
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Geometric, Lorentzian, Hodge-Pullback, and Intrinsic-Vacuum Helpers for Seam C3

Provides reusable infrastructure for `InfinityAndCorners`:
1. Basic openness, symmetry-flow invariance, and `killingBasisMatrix` involutivity helpers.
2. Lorentzian index-one linear algebra (`unit_timelike_orth_posDef`,
   `form_lt_zero_of_orth_four_orthonormal`, `lapseSq_le_sq_form_normal`, and time-orientation
   invariance of `S.stationFlow` and `S.axialFlow` preserving `S.exterior` and `regularExterior S`).
3. General Schur-complement pullback of `c2.hodge_on_chart` onto any smooth 2D section
   `σ : Plane → regularExterior S` (`hodge_pullback_general`), powering spatial infinity,
   axis-axis corners, and nondegenerate horizon poles uniformly.
4. Transfer of intrinsic 5D vacuum (`S.vacuum`) along any stationary-equivariant local
   diffeomorphism `Coord5 → S.M` into `Asymptotics.ricci5 = 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners

open Filter Finset Matrix Set Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## Section 1: Basic Exterior, Symmetry-Flow, and Basis-Matrix Helpers -/

/-- The domain of outer communications `S.exterior` is open in `S.M` (immediately from
`S.exterior_stronglyCausal` applied to `W = Set.univ`). -/
theorem isOpen_exterior (S : SmoothVacuumBlackHoleExterior) : IsOpen S.exterior := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hV_open, hxV, hVsub, _⟩ := S.exterior_stronglyCausal x hx Set.univ isOpen_univ trivial
  exact ⟨V, fun y hy => (hVsub hy).2, hV_open, hxV⟩

/-- The stationary asymptotically flat end `S.endRegion` is contained in `S.exterior`. -/
theorem endRegion_subset_exterior (S : SmoothVacuumBlackHoleExterior) :
    S.endRegion ⊆ S.exterior := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := hp
  have hr : S.R_end < spatialRadius x := hx
  have hrad_shift : ∀ s : ℝ, spatialRadius (timeShift5 s x) = spatialRadius x := by
    intro s
    simp [spatialRadius, timeShift5]
  have hcurve_eq : ∀ s : ℝ, S.stationFlow s (S.endChart x) = S.endChart (timeShift5 s x) :=
    fun s => (S.endChart_station s x hr).symm
  have hmem : ∀ s : ℝ, S.stationFlow s (S.endChart x) ∈ S.endRegion := by
    intro s
    rw [hcurve_eq s]
    exact ⟨timeShift5 s x, by change S.R_end < spatialRadius (timeShift5 s x); rw [hrad_shift]; exact hr, rfl⟩
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun s : ℝ => S.stationFlow s (S.endChart x)) :=
    S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hvel : ∀ s : ℝ, curveVelocity (I := 𝓘(ℝ, Coord5))
      (fun τ : ℝ => S.stationFlow τ (S.endChart x)) s = S.T (S.stationFlow s (S.endChart x)) := by
    intro s
    have hcomp : (fun τ : ℝ => S.stationFlow τ (S.endChart x)) =
        (fun τ : ℝ => S.stationFlow τ (S.stationFlow s (S.endChart x))) ∘ (fun τ : ℝ => τ - s) := by
      funext τ
      simp only [Function.comp_apply, ← S.station_add, sub_add_cancel]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => S.stationFlow τ (S.endChart x)) s (1 : ℝ) =
      S.T ((fun τ : ℝ => S.stationFlow τ (S.endChart x)) s)
    rw [hcomp]
    have hdiff1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        (fun τ : ℝ => S.stationFlow τ (S.stationFlow s (S.endChart x))) (s - s) :=
      (S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
    have hdiff2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ - s) s :=
      ((contDiff_id.sub contDiff_const).contMDiff (n := ∞)).mdifferentiable (by simp) s
    have hchain := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
        (g := fun τ : ℝ => S.stationFlow τ (S.stationFlow s (S.endChart x)))
        (f := fun τ : ℝ => τ - s) s hdiff1 hdiff2)
    have hdsub : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ - s) s (1 : ℝ) = (1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      have h1 : HasFDerivAt (fun τ : ℝ => τ - s) (ContinuousLinearMap.id ℝ ℝ) s :=
        (hasFDerivAt_id s).sub_const s
      rw [h1.fderiv]
      rfl
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
        ((fun τ : ℝ => S.stationFlow τ (S.stationFlow s (S.endChart x))) ∘ (fun τ : ℝ => τ - s)) s) (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => S.stationFlow τ (S.stationFlow s (S.endChart x))) (s - s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ - s) s (1 : ℝ)) at hchain
    refine hchain.trans ?_
    rw [hdsub]
    have hsub0 : s - s = 0 := sub_self s
    have h0 : S.stationFlow 0 (S.stationFlow s (S.endChart x)) = S.stationFlow s (S.endChart x) :=
      S.station_zero _
    have hgen : ∀ (t : ℝ) (ht : t = 0),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5)
          (fun τ : ℝ => S.stationFlow τ (S.stationFlow s (S.endChart x))) t (1 : ℝ) =
        S.T (S.stationFlow t (S.stationFlow s (S.endChart x))) := by
      rintro _ rfl
      rw [h0]
      exact (S.T_gen (S.stationFlow s (S.endChart x))).symm
    exact hgen (s - s) hsub0
  have hpiece : ∀ a b : ℝ, a < b →
      S.timeOrient.TimelikePiece (S.stationFlow a (S.endChart x)) (S.stationFlow b (S.endChart x)) := by
    intro a b hab
    refine ⟨⟨a, b, hab, fun s => S.stationFlow s (S.endChart x), rfl, rfl,
      fun t _ => hsmooth.contMDiffAt⟩, ?_⟩
    refine ⟨hsmooth.contMDiffOn, fun t _ => ?_⟩
    rw [hvel t]
    exact S.end_T_futureTimelike _ (hmem t)
  refine ⟨⟨S.stationFlow 1 (S.endChart x), hmem 1, ?_⟩,
          ⟨S.stationFlow (-1) (S.endChart x), hmem (-1), ?_⟩⟩
  · simpa [S.station_zero] using (hpiece 0 1 zero_lt_one).chronological
  · simpa [S.station_zero] using (hpiece (-1) 0 (by norm_num)).chronological

/-- Symmetry of the `3 × 3` Killing Gram matrix `S.killingGram p`. -/
theorem killingGram_symm (S : SmoothVacuumBlackHoleExterior) (p : S.M) :
    (S.killingGram p)ᵀ = S.killingGram p := by
  ext i j
  simp [SmoothVacuumBlackHoleExterior.killingGram, Matrix.transpose_apply, S.g.symmetric]

private theorem mfderiv_comp_curve_zero {S : SmoothVacuumBlackHoleExterior}
    {φ : S.M → S.M} {γ₁ γ₂ : ℝ → S.M} {p : S.M}
    (hγ₁0 : γ₁ 0 = p) (hcomp : φ ∘ γ₁ = γ₂)
    (hφ : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) φ p)
    (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ₁ 0) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) φ p (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ₁ 0 (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ₂ 0 (1 : ℝ) := by
  subst hγ₁0
  subst hcomp
  exact (congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) 0 hφ hγ₁)).symm

/-- Pushforward of `T` by `stationFlow s` equals `T`. -/
theorem mfderiv_stationFlow_T (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (S.T p) = S.T (S.stationFlow s p) := by
  rw [S.T_gen p, S.T_gen (S.stationFlow s p)]
  exact mfderiv_comp_curve_zero (S.station_zero p)
    (funext fun τ => by simp only [Function.comp_apply, ← S.station_add, add_comm])
    ((S.station_smooth.comp ((contMDiff_const (c := s)).prodMk contMDiff_id)).mdifferentiable (by simp) _)
    ((S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _)

/-- Pushforward of `Φ₁` by `stationFlow s` equals `Φ₁`. -/
theorem mfderiv_stationFlow_Φ₁ (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (S.Φ₁ p) = S.Φ₁ (S.stationFlow s p) := by
  rw [S.Φ₁_gen p, S.Φ₁_gen (S.stationFlow s p)]
  exact mfderiv_comp_curve_zero (S.axial_zero p)
    (funext fun θ => S.flow_comm s θ 0 p)
    ((S.station_smooth.comp ((contMDiff_const (c := s)).prodMk contMDiff_id)).mdifferentiable (by simp) _)
    ((S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).mdifferentiable (by simp) _)

/-- Pushforward of `Φ₂` by `stationFlow s` equals `Φ₂`. -/
theorem mfderiv_stationFlow_Φ₂ (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (S.Φ₂ p) = S.Φ₂ (S.stationFlow s p) := by
  rw [S.Φ₂_gen p, S.Φ₂_gen (S.stationFlow s p)]
  exact mfderiv_comp_curve_zero (S.axial_zero p)
    (funext fun θ => S.flow_comm s 0 θ p)
    ((S.station_smooth.comp ((contMDiff_const (c := s)).prodMk contMDiff_id)).mdifferentiable (by simp) _)
    ((S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).mdifferentiable (by simp) _)

/-- Pushforward of `T` by `axialFlow θ₁ θ₂` equals `T`. -/
theorem mfderiv_axialFlow_T (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (S.T p) = S.T (S.axialFlow θ₁ θ₂ p) := by
  rw [S.T_gen p, S.T_gen (S.axialFlow θ₁ θ₂ p)]
  exact mfderiv_comp_curve_zero (S.station_zero p)
    (funext fun τ => (S.flow_comm τ θ₁ θ₂ p).symm)
    ((S.axial_smooth.comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id)).mdifferentiable (by simp) _)
    ((S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _)

/-- Pushforward of `Φ₁` by `axialFlow θ₁ θ₂` equals `Φ₁`. -/
theorem mfderiv_axialFlow_Φ₁ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (S.Φ₁ p) =
      S.Φ₁ (S.axialFlow θ₁ θ₂ p) := by
  rw [S.Φ₁_gen p, S.Φ₁_gen (S.axialFlow θ₁ θ₂ p)]
  exact mfderiv_comp_curve_zero (S.axial_zero p)
    (funext fun τ => by simp only [Function.comp_apply, ← S.axial_add, add_comm, add_zero])
    ((S.axial_smooth.comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id)).mdifferentiable (by simp) _)
    ((S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).mdifferentiable (by simp) _)

/-- Pushforward of `Φ₂` by `axialFlow θ₁ θ₂` equals `Φ₂`. -/
theorem mfderiv_axialFlow_Φ₂ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (S.Φ₂ p) =
      S.Φ₂ (S.axialFlow θ₁ θ₂ p) := by
  rw [S.Φ₂_gen p, S.Φ₂_gen (S.axialFlow θ₁ θ₂ p)]
  exact mfderiv_comp_curve_zero (S.axial_zero p)
    (funext fun τ => by simp only [Function.comp_apply, ← S.axial_add, add_comm, add_zero])
    ((S.axial_smooth.comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id)).mdifferentiable (by simp) _)
    ((S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).mdifferentiable (by simp) _)

/-- `S.killingGram` is invariant under `S.stationFlow`. -/
theorem killingGram_station (S : SmoothVacuumBlackHoleExterior) (s : ℝ) (p : S.M) :
    S.killingGram (S.stationFlow s p) = S.killingGram p := by
  have hk : ∀ k : Fin 3,
      ![S.T (S.stationFlow s p), S.Φ₁ (S.stationFlow s p), S.Φ₂ (S.stationFlow s p)] k =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) p (![S.T p, S.Φ₁ p, S.Φ₂ p] k) := by
    intro k; fin_cases k
    · exact (mfderiv_stationFlow_T S s p).symm
    · exact (mfderiv_stationFlow_Φ₁ S s p).symm
    · exact (mfderiv_stationFlow_Φ₂ S s p).symm
  ext i j
  simp only [SmoothVacuumBlackHoleExterior.killingGram, Matrix.of_apply]
  rw [hk i, hk j, S.station_isom]

/-- `S.killingGram` is invariant under `S.axialFlow`. -/
theorem killingGram_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    S.killingGram (S.axialFlow θ₁ θ₂ p) = S.killingGram p := by
  have hk : ∀ k : Fin 3,
      ![S.T (S.axialFlow θ₁ θ₂ p), S.Φ₁ (S.axialFlow θ₁ θ₂ p), S.Φ₂ (S.axialFlow θ₁ θ₂ p)] k =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p (![S.T p, S.Φ₁ p, S.Φ₂ p] k) := by
    intro k; fin_cases k
    · exact (mfderiv_axialFlow_T S θ₁ θ₂ p).symm
    · exact (mfderiv_axialFlow_Φ₁ S θ₁ θ₂ p).symm
    · exact (mfderiv_axialFlow_Φ₂ S θ₁ θ₂ p).symm
  ext i j
  simp only [SmoothVacuumBlackHoleExterior.killingGram, Matrix.of_apply]
  rw [hk i, hk j, S.axial_isom]

/-- `killingBasisMatrix 1 B` is symmetric and involutive with determinant `±1` for
`B ∈ {1, Bridges.angularSwapMat}`. -/
theorem killingBasisMatrix_props {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : B = 1 ∨ B = Bridges.angularSwapMat) :
    let P := killingBasisMatrix 1 B
    Pᵀ = P ∧ P * P = 1 ∧ P.det ^ 2 = 1 := by
  rcases hB with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [killingBasisMatrix]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [killingBasisMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [killingBasisMatrix, Matrix.det_fin_three]
  · refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [killingBasisMatrix, Bridges.angularSwapMat]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [killingBasisMatrix, Bridges.angularSwapMat, Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num [killingBasisMatrix, Bridges.angularSwapMat, Matrix.det_fin_three]

/-- `det (c2.w.g (c2.orbitMap p)) = det (S.killingGram p)` on `S.exterior`. -/
theorem det_gram_eq (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (c2 : GlobalWeylMapData S c1) {p : S.M} (hp : p ∈ S.exterior) :
    (c2.w.g (c2.orbitMap p)).det = (S.killingGram p).det := by
  rw [c2.gram_pullback p hp, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hd := (killingBasisMatrix_props c2.basis_std_or_swap).2.2
  calc (killingBasisMatrix 1 c2.basis).det * (S.killingGram p).det *
        (killingBasisMatrix 1 c2.basis).det
      = (killingBasisMatrix 1 c2.basis).det ^ 2 * (S.killingGram p).det := by ring
    _ = (S.killingGram p).det := by rw [hd, one_mul]

/-- Along `regularExterior S`, the first Weyl coordinate equals `2 √(-det (S.killingGram p))`. -/
theorem orbitMap_y_eq_doubledArea (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (c2 : GlobalWeylMapData S c1) {p : S.M} (hp : p ∈ regularExterior S) :
    (c2.orbitMap p).1 = 2 * Real.sqrt (-(S.killingGram p).det) := by
  have hy_pos : 0 < (c2.orbitMap p).1 := (c2.orbitMap_pos_iff p hp.1).2 hp.2
  have harea := c2.chart.area (c2.orbitMap p) hy_pos
  rw [det_gram_eq S c1 c2 hp.1] at harea
  have hsq : -(S.killingGram p).det = ((c2.orbitMap p).1 / 2) ^ 2 := by linarith
  rw [hsq, Real.sqrt_sq (by linarith)]
  ring

private lemma contMDiff_prod_tangent_horiz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : SmoothVacuumBlackHoleExterior) (IE : ModelWithCorners ℝ E E) (hIE : IE = 𝓘(ℝ, E))
    (a w : E) :
    ContMDiff 𝓘(ℝ, Coord5) (IE.prod 𝓘(ℝ, Coord5)).tangent ∞
      (fun p : S.M => (⟨(a, p), (w, (0 : Coord5))⟩ : TangentBundle (IE.prod 𝓘(ℝ, Coord5)) (E × S.M))) := by
  subst hIE
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨((contMDiff_const (c := a)).prodMk (contMDiff_id (n := ∞))).contMDiffAt, ?_⟩
  have hev : (fun q : S.M =>
      (trivializationAt (E × Coord5) (TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, Coord5))) (a, p)
        (⟨(a, q), (w, (0 : Coord5))⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, Coord5)) (E × S.M))).2) =ᶠ[𝓝 p]
      (fun _ : S.M => (w, (0 : Coord5))) := by
    filter_upwards [(chartAt Coord5 p).open_source.mem_nhds (mem_chart_source Coord5 p)] with q hq
    simp only [TangentBundle.trivializationAt_apply]
    have hq_mem : q ∈ (chartAt Coord5 q).source := mem_chart_source Coord5 q
    have htr : DifferentiableAt ℝ ((chartAt Coord5 p) ∘ (chartAt Coord5 q).symm) (chartAt Coord5 q q) := by
      have hsm := (contDiffGroupoid ∞ 𝓘(ℝ, Coord5)).compatible
        (chart_mem_atlas Coord5 q) (chart_mem_atlas Coord5 p)
      have hmem : chartAt Coord5 q q ∈ ((chartAt Coord5 q).symm.trans (chartAt Coord5 p)).source := by
        simp [hq, hq_mem]
      have hopen : IsOpen ((chartAt Coord5 q).symm.trans (chartAt Coord5 p)).source :=
        ((chartAt Coord5 q).symm.trans (chartAt Coord5 p)).open_source
      have h1 : ContDiffWithinAt ℝ ∞ ((chartAt Coord5 p) ∘ (chartAt Coord5 q).symm)
          ((chartAt Coord5 q).symm.trans (chartAt Coord5 p)).source (chartAt Coord5 q q) := by
        simpa [OpenPartialHomeomorph.trans_toPartialEquiv] using
          hsm.1 (chartAt Coord5 q q) ⟨hmem, Set.mem_range_self _⟩
      exact (h1.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    have hmap : ((chartAt (ModelProd E Coord5) (a, p)).extend (𝓘(ℝ, E).prod 𝓘(ℝ, Coord5)) ∘
        ((chartAt (ModelProd E Coord5) (a, q)).extend (𝓘(ℝ, E).prod 𝓘(ℝ, Coord5))).symm) =
        fun z : E × Coord5 => (z.1, (chartAt Coord5 p) ((chartAt Coord5 q).symm z.2)) := by
      funext z; rfl
    have hfd : HasFDerivAt (fun z : E × Coord5 => (z.1, (chartAt Coord5 p) ((chartAt Coord5 q).symm z.2)))
        ((ContinuousLinearMap.id ℝ E).prodMap
          (fderiv ℝ ((chartAt Coord5 p) ∘ (chartAt Coord5 q).symm) (chartAt Coord5 q q)))
        (a, chartAt Coord5 q q) :=
      HasFDerivAt.prodMap (a, chartAt Coord5 q q) (hasFDerivAt_id (𝕜 := ℝ) a) htr.hasFDerivAt
    have hrng : Set.range (𝓘(ℝ, E).prod 𝓘(ℝ, Coord5)) = Set.univ := by
      ext z; simp
    change fderivWithin ℝ
        ((chartAt (ModelProd E Coord5) (a, p)).extend (𝓘(ℝ, E).prod 𝓘(ℝ, Coord5)) ∘
          ((chartAt (ModelProd E Coord5) (a, q)).extend (𝓘(ℝ, E).prod 𝓘(ℝ, Coord5))).symm)
        (Set.range (𝓘(ℝ, E).prod 𝓘(ℝ, Coord5))) (a, chartAt Coord5 q q) (w, (0 : Coord5)) = (w, (0 : Coord5))
    rw [hrng, fderivWithin_univ, hmap, hfd.fderiv]
    simp
  exact (contMDiffAt_const (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, E × Coord5)) (c := (w, (0 : Coord5)))).congr_of_eventuallyEq hev

private lemma contMDiff_prod_tangent_horiz_R2
    (S : SmoothVacuumBlackHoleExterior) (a w : ℝ × ℝ) :
    ContMDiff 𝓘(ℝ, Coord5) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)).tangent ∞
      (fun p : S.M =>
        (⟨(a, p), (w, (0 : Coord5))⟩ :
          TangentBundle ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) ((ℝ × ℝ) × S.M))) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨((contMDiff_const (c := a)).prodMk (contMDiff_id (n := ∞))).contMDiffAt, ?_⟩
  have hev : (fun q : S.M =>
      (trivializationAt ((ℝ × ℝ) × Coord5)
        (TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))) (a, p)
        (⟨(a, q), (w, (0 : Coord5))⟩ :
          TangentBundle ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) ((ℝ × ℝ) × S.M))).2) =ᶠ[𝓝 p]
      (fun _ : S.M => (w, (0 : Coord5))) := by
    filter_upwards [(chartAt Coord5 p).open_source.mem_nhds (mem_chart_source Coord5 p)] with q hq
    simp only [TangentBundle.trivializationAt_apply]
    have hq_mem : q ∈ (chartAt Coord5 q).source := mem_chart_source Coord5 q
    have htr : DifferentiableAt ℝ ((chartAt Coord5 p) ∘ (chartAt Coord5 q).symm) (chartAt Coord5 q q) := by
      have hsm := (contDiffGroupoid ∞ 𝓘(ℝ, Coord5)).compatible
        (chart_mem_atlas Coord5 q) (chart_mem_atlas Coord5 p)
      have hmem : chartAt Coord5 q q ∈ ((chartAt Coord5 q).symm.trans (chartAt Coord5 p)).source := by
        simp [hq, hq_mem]
      have hopen : IsOpen ((chartAt Coord5 q).symm.trans (chartAt Coord5 p)).source :=
        ((chartAt Coord5 q).symm.trans (chartAt Coord5 p)).open_source
      have h1 : ContDiffWithinAt ℝ ∞ ((chartAt Coord5 p) ∘ (chartAt Coord5 q).symm)
          ((chartAt Coord5 q).symm.trans (chartAt Coord5 p)).source (chartAt Coord5 q q) := by
        simpa [OpenPartialHomeomorph.trans_toPartialEquiv] using
          hsm.1 (chartAt Coord5 q q) ⟨hmem, Set.mem_range_self _⟩
      exact (h1.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    have hmap : ((chartAt (ModelProd (ModelProd ℝ ℝ) Coord5) (a, p)).extend ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) ∘
        ((chartAt (ModelProd (ModelProd ℝ ℝ) Coord5) (a, q)).extend ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))).symm) =
        fun z : (ℝ × ℝ) × Coord5 => (z.1, (chartAt Coord5 p) ((chartAt Coord5 q).symm z.2)) := by
      funext z; rfl
    have hfd : HasFDerivAt (fun z : (ℝ × ℝ) × Coord5 => (z.1, (chartAt Coord5 p) ((chartAt Coord5 q).symm z.2)))
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap
          (fderiv ℝ ((chartAt Coord5 p) ∘ (chartAt Coord5 q).symm) (chartAt Coord5 q q)))
        (a, chartAt Coord5 q q) :=
      HasFDerivAt.prodMap (a, chartAt Coord5 q q) (hasFDerivAt_id (𝕜 := ℝ) a) htr.hasFDerivAt
    have hrng : Set.range ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) = Set.univ := by
      ext z; simp
    change fderivWithin ℝ
        ((chartAt (ModelProd (ModelProd ℝ ℝ) Coord5) (a, p)).extend ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) ∘
          ((chartAt (ModelProd (ModelProd ℝ ℝ) Coord5) (a, q)).extend ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))).symm)
        (Set.range ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))) (a, chartAt Coord5 q q) (w, (0 : Coord5)) = (w, (0 : Coord5))
    rw [hrng, fderivWithin_univ, hmap, hfd.fderiv]
    simp
  exact (contMDiffAt_const (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, (ℝ × ℝ) × Coord5)) (c := (w, (0 : Coord5)))).congr_of_eventuallyEq hev

/-- Smoothness of `S.T` as a section of the tangent bundle. -/
theorem smooth_T (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
      (fun p => Bundle.TotalSpace.mk' Coord5 p (S.T p)) := by
  let sec1 : S.M → TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (ℝ × S.M) :=
    fun p => ⟨((0 : ℝ), p), ((1 : ℝ), (0 : Coord5))⟩
  have h1 : ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)).tangent ∞ sec1 :=
    contMDiff_prod_tangent_horiz S 𝓘(ℝ, ℝ) rfl (0 : ℝ) (1 : ℝ)
  have h2 := (S.station_smooth.contMDiff_tangentMap (by simp)).comp h1
  refine h2.congr fun p => ?_
  have hbase : S.stationFlow 0 p = p := S.station_zero p
  have hfib : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
      (fun q : ℝ × S.M => S.stationFlow q.1 q.2) (0, p) ((1 : ℝ), (0 : Coord5)) =
      hbase.symm ▸ S.T p := by
    have hcomp : (fun τ : ℝ => S.stationFlow τ p) =
        (fun q : ℝ × S.M => S.stationFlow q.1 q.2) ∘ (fun τ : ℝ => (τ, p)) := rfl
    have hmd1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun q : ℝ × S.M => S.stationFlow q.1 q.2) (0, p) :=
      S.station_smooth.mdifferentiable (by simp) _
    have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun τ : ℝ => (τ, p)) 0 :=
      ((contMDiff_id (n := ∞)).prodMk contMDiff_const).mdifferentiable (by simp) _
    have hchain := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp 0 hmd1 hmd2)
    have hprod := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
      (f := id) (g := fun _ : ℝ => p) (x := (0 : ℝ))
      mdifferentiableAt_id mdifferentiableAt_const
    have hdir : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun τ : ℝ => (τ, p)) 0 (1 : ℝ) =
        ((1 : ℝ), (0 : Coord5)) := by
      change (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun x : ℝ => (id x, p)) 0) (1 : ℝ) = _
      rw [hprod, mfderiv_id, mfderiv_const]
      rfl
    have hval : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun q : ℝ × S.M => S.stationFlow q.1 q.2) (0, p) ((1 : ℝ), (0 : Coord5)) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => S.stationFlow τ p) 0 (1 : ℝ) := by
      rw [hcomp, ← hdir]
      exact hchain.symm
    rw [hval]
    have hT := S.T_gen p
    generalize hq : S.stationFlow 0 p = q at hbase hT ⊢
    subst hbase
    exact hT.symm
  symm
  refine Bundle.TotalSpace.ext hbase ?_
  change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
      (fun q : ℝ × S.M => S.stationFlow q.1 q.2) (0, p)
      ((1 : ℝ), (0 : Coord5)) ≍ S.T p
  rw [hfib]
  generalize S.stationFlow 0 p = q at hbase ⊢
  subst hbase; rfl

theorem smooth_Φ₁ (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
      (fun p => Bundle.TotalSpace.mk' Coord5 p (S.Φ₁ p)) := by
  let sec1 : S.M → TangentBundle ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) ((ℝ × ℝ) × S.M) :=
    fun p => ⟨(((0 : ℝ), (0 : ℝ)), p), (((1 : ℝ), (0 : ℝ)), (0 : Coord5))⟩
  have h1 : ContMDiff 𝓘(ℝ, Coord5) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)).tangent ∞ sec1 :=
    contMDiff_prod_tangent_horiz_R2 S ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ))
  have h2 := (S.axial_smooth.contMDiff_tangentMap (by simp)).comp h1
  refine h2.congr fun p => ?_
  have hbase : S.axialFlow 0 0 p = p := S.axial_zero p
  have hfib : mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
      (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p)
      (((1 : ℝ), (0 : ℝ)), (0 : Coord5)) = hbase.symm ▸ S.Φ₁ p := by
    have hcomp : (fun τ : ℝ => S.axialFlow τ 0 p) =
        (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ∘ (fun τ : ℝ => ((τ, (0 : ℝ)), p)) := rfl
    have hmd1 := S.axial_smooth.mdifferentiable (by simp) ((0, 0), p)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
        (fun τ : ℝ => ((τ, (0 : ℝ)), p)) 0 :=
      (((contMDiff_id (n := ∞)).prodMk contMDiff_const).prodMk contMDiff_const).mdifferentiable (by simp) 0
    have hchain := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp 0 hmd1 hmd2)
    have hprod1 := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
      (f := fun τ : ℝ => (τ, (0 : ℝ))) (g := fun _ : ℝ => p) (x := (0 : ℝ))
      (((contMDiff_id (n := ∞)).prodMk contMDiff_const).mdifferentiable (by simp) 0) mdifferentiableAt_const
    have hprod2 := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (f := id) (g := fun _ : ℝ => (0 : ℝ)) (x := (0 : ℝ))
      mdifferentiableAt_id mdifferentiableAt_const
    have hdir : mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
        (fun τ : ℝ => ((τ, (0 : ℝ)), p)) 0 (1 : ℝ) =
        (((1 : ℝ), (0 : ℝ)), (0 : Coord5)) := by
      rw [hprod1]
      change ((mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun x : ℝ => (id x, (0 : ℝ))) 0).prod
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun _ : ℝ => p) 0)) (1 : ℝ) = _
      rw [hprod2, mfderiv_id, mfderiv_const, mfderiv_const]
      rfl
    have hval : mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p)
        (((1 : ℝ), (0 : ℝ)), (0 : Coord5)) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => S.axialFlow τ 0 p) 0 (1 : ℝ) := by
      rw [hcomp, ← hdir]
      exact hchain.symm
    rw [hval]
    have hΦ := S.Φ₁_gen p
    generalize hq : S.axialFlow 0 0 p = q at hbase hΦ ⊢
    subst hbase
    exact hΦ.symm
  symm
  refine Bundle.TotalSpace.ext hbase ?_
  change mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
      (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p)
      (((1 : ℝ), (0 : ℝ)), (0 : Coord5)) ≍ S.Φ₁ p
  rw [hfib]
  generalize S.axialFlow 0 0 p = q at hbase ⊢
  subst hbase; rfl

theorem smooth_Φ₂ (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
      (fun p => Bundle.TotalSpace.mk' Coord5 p (S.Φ₂ p)) := by
  let sec1 : S.M → TangentBundle ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) ((ℝ × ℝ) × S.M) :=
    fun p => ⟨(((0 : ℝ), (0 : ℝ)), p), (((0 : ℝ), (1 : ℝ)), (0 : Coord5))⟩
  have h1 : ContMDiff 𝓘(ℝ, Coord5) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)).tangent ∞ sec1 :=
    contMDiff_prod_tangent_horiz_R2 S ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  have h2 := (S.axial_smooth.contMDiff_tangentMap (by simp)).comp h1
  refine h2.congr fun p => ?_
  have hbase : S.axialFlow 0 0 p = p := S.axial_zero p
  have hfib : mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
      (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p)
      (((0 : ℝ), (1 : ℝ)), (0 : Coord5)) = hbase.symm ▸ S.Φ₂ p := by
    have hcomp : (fun τ : ℝ => S.axialFlow 0 τ p) =
        (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ∘ (fun τ : ℝ => (((0 : ℝ), τ), p)) := rfl
    have hmd1 := S.axial_smooth.mdifferentiable (by simp) ((0, 0), p)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
        (fun τ : ℝ => (((0 : ℝ), τ), p)) 0 :=
      ((contMDiff_const.prodMk (contMDiff_id (n := ∞))).prodMk contMDiff_const).mdifferentiable (by simp) 0
    have hchain := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp 0 hmd1 hmd2)
    have hprod1 := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
      (f := fun τ : ℝ => ((0 : ℝ), τ)) (g := fun _ : ℝ => p) (x := (0 : ℝ))
      ((contMDiff_const.prodMk (contMDiff_id (n := ∞))).mdifferentiable (by simp) 0) mdifferentiableAt_const
    have hprod2 := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (f := fun _ : ℝ => (0 : ℝ)) (g := id) (x := (0 : ℝ))
      mdifferentiableAt_const mdifferentiableAt_id
    have hdir : mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
        (fun τ : ℝ => (((0 : ℝ), τ), p)) 0 (1 : ℝ) =
        (((0 : ℝ), (1 : ℝ)), (0 : Coord5)) := by
      rw [hprod1]
      change ((mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun x : ℝ => ((0 : ℝ), id x)) 0).prod
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun _ : ℝ => p) 0)) (1 : ℝ) = _
      rw [hprod2, mfderiv_id, mfderiv_const, mfderiv_const]
      rfl
    have hval : mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p)
        (((0 : ℝ), (1 : ℝ)), (0 : Coord5)) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => S.axialFlow 0 τ p) 0 (1 : ℝ) := by
      rw [hcomp, ← hdir]
      exact hchain.symm
    rw [hval]
    have hΦ := S.Φ₂_gen p
    generalize hq : S.axialFlow 0 0 p = q at hbase hΦ ⊢
    subst hbase
    exact hΦ.symm
  symm
  refine Bundle.TotalSpace.ext hbase ?_
  change mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
      (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p)
      (((0 : ℝ), (1 : ℝ)), (0 : Coord5)) ≍ S.Φ₂ p
  rw [hfib]
  generalize S.axialFlow 0 0 p = q at hbase ⊢
  subst hbase; rfl

/-- Each entry `(i, j)` of `S.killingGram` is smooth on `S.M`. -/
theorem smooth_killingGram_entry (S : SmoothVacuumBlackHoleExterior) (i j : Fin 3) :
    ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun p => S.killingGram p i j) := by
  have hK : ∀ k : Fin 3, ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
      (fun p => Bundle.TotalSpace.mk' Coord5 p (![S.T p, S.Φ₁ p, S.Φ₂ p] k)) := by
    intro k; fin_cases k
    · exact smooth_T S
    · exact smooth_Φ₁ S
    · exact smooth_Φ₂ S
  intro p
  have h : ContMDiffAt 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5).prod 𝓘(ℝ, ℝ)) ∞
      (fun q => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial S.M ℝ) q (S.killingGram q i j)) p :=
    (S.g.smooth_form p).clm_bundle_apply₂ (hK i p) (hK j p)
  exact (Bundle.contMDiffAt_section p).mp h

/-- `S.killingGram` is continuous on `S.M`. -/
theorem continuous_killingGram (S : SmoothVacuumBlackHoleExterior) :
    Continuous S.killingGram := by
  refine continuous_pi fun i => continuous_pi fun j => (smooth_killingGram_entry S i j).continuous

/-! ## Section 2: Lorentzian Linear Algebra & Symmetry-Flow Preservation of `S.exterior` -/

/-- The orthogonal complement of any unit timelike vector `N` (`g(N, N) = -1`) is positive
definite. -/
theorem unit_timelike_orth_posDef (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    {N : TangentSpace 𝓘(ℝ, Coord5) p} (hN : S.g.form p N N = -1)
    {u : TangentSpace 𝓘(ℝ, Coord5) p} (huN : S.g.form p N u = 0) (hu0 : u ≠ 0) :
    0 < S.g.form p u u := by
  obtain ⟨t, ht, ht_pos⟩ := S.g.index_one p
  let a := S.g.form p t N
  let b := S.g.form p t u
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hN0 : N ≠ 0 := by intro h; rw [h, map_zero] at hN; simp at hN
    have hpos := ht_pos N ha0 hN0
    linarith
  let w := b • N - a • u
  have hwt : S.g.form p t w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul, a, b]
    ring
  have hww : S.g.form p w w = -b ^ 2 + a ^ 2 * S.g.form p u u := by
    have huN' : S.g.form p u N = 0 := by rw [S.g.symmetric]; exact huN
    simp only [w, map_sub, map_smul, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hN, huN, huN']
    ring
  have hw0 : w ≠ 0 := by
    intro hw
    have hNu : S.g.form p N w = 0 := by rw [hw, map_zero]
    simp only [w, map_sub, map_smul, smul_eq_mul, hN, huN] at hNu
    have hb0 : b = 0 := by linarith
    have hau : a • u = 0 := by
      have : b • N - a • u = 0 := hw
      rw [hb0, zero_smul, zero_sub, neg_eq_zero] at this
      exact this
    exact hu0 ((smul_eq_zero.mp hau).resolve_left ha_ne)
  have hpos := ht_pos w hwt hw0
  rw [hww] at hpos
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha_ne
  nlinarith [sq_nonneg b]

/-- Two timelike vectors cannot be orthogonal in a Lorentzian metric. -/
theorem form_ne_zero_of_timelike (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    {u v : TangentSpace 𝓘(ℝ, Coord5) p}
    (hu : S.g.form p u u < 0) (hv : S.g.form p v v < 0) :
    S.g.form p u v ≠ 0 := by
  intro h0
  let α := Real.sqrt (-S.g.form p u u)
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  let N := α⁻¹ • u
  have hN : S.g.form p N N = -1 := by
    simp only [N, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : α ^ 2 = -S.g.form p u u := Real.sq_sqrt (by linarith)
    field_simp [hα.ne']; linarith
  have hNv : S.g.form p N v = 0 := by simp [N, h0]
  have hv0 : v ≠ 0 := by intro h; rw [h, map_zero] at hv; linarith
  linarith [unit_timelike_orth_posDef S p hN hNv hv0]

/-- Any smooth 1-parameter family of isometries connected to the identity preserves the global
time orientation `S.timeOrient`. -/
private theorem isometry_homotopy_preserves_future (S : SmoothVacuumBlackHoleExterior)
    {φ : ℝ → S.M → S.M}
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ (fun x : ℝ × S.M => φ x.1 x.2))
    (h0 : ∀ p, φ 0 p = p)
    (hisom : ∀ τ p u v, S.g.form (φ τ p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (φ τ) p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (φ τ) p v) = S.g.form p u v)
    (τ : ℝ) (p : S.M) {v : TangentSpace 𝓘(ℝ, Coord5) p}
    (htime : S.g.form p v v < 0) (hf : S.g.form p (S.timeOrient.field p) v < 0) :
    S.g.form (φ τ p) (S.timeOrient.field (φ τ p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (φ τ) p v) < 0 := by
  let push : ℝ → TangentBundle 𝓘(ℝ, Coord5) S.M := fun s =>
    Bundle.TotalSpace.mk' Coord5 (φ s p) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (φ s) p v)
  have hpush_cont : Continuous push := by
    let sec1 : ℝ → TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (ℝ × S.M) :=
      fun s => ⟨(s, p), ((0 : ℝ), v)⟩
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)).tangent ∞ sec1 := by
      intro s₀
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨((contMDiff_id (n := ∞)).prodMk contMDiff_const).contMDiffAt, ?_⟩
      have heq_triv : (fun s : ℝ =>
          (trivializationAt (ℝ × Coord5) (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))) (s₀, p)
            (sec1 s)).2) = fun _ : ℝ => ((0 : ℝ), (v : Coord5)) := by
        funext s
        simp only [sec1, TangentBundle.trivializationAt_apply]
        have hrng : Set.range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) = Set.univ := by ext z; simp
        have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ (chartAt Coord5 p).target) :=
          isOpen_univ.prod (chartAt Coord5 p).open_target
        have hmem : (s, chartAt Coord5 p p) ∈ (Set.univ : Set ℝ) ×ˢ (chartAt Coord5 p).target :=
          ⟨trivial, mem_chart_target Coord5 p⟩
        have hev_id : ((chartAt (ModelProd ℝ Coord5) (s₀, p)).extend (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) ∘
            ((chartAt (ModelProd ℝ Coord5) (s, p)).extend (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))).symm) =ᶠ[𝓝 (s, chartAt Coord5 p p)]
            id := by
          filter_upwards [hopen.mem_nhds hmem] with z hz
          exact Prod.ext rfl ((chartAt Coord5 p).right_inv hz.2)
        change fderivWithin ℝ
            ((chartAt (ModelProd ℝ Coord5) (s₀, p)).extend (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) ∘
              ((chartAt (ModelProd ℝ Coord5) (s, p)).extend (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))).symm)
            (Set.range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))) (s, chartAt Coord5 p p) ((0 : ℝ), (v : Coord5)) =
            ((0 : ℝ), (v : Coord5))
        rw [hrng, fderivWithin_univ, hev_id.fderiv_eq, fderiv_id]
        rfl
      rw [heq_triv]
      exact contMDiffAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × Coord5))
    have h2 := (hsm.contMDiff_tangentMap (by simp)).comp h1
    have heq : push = fun s => tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun x : ℝ × S.M => φ x.1 x.2) (sec1 s) := by
      funext s
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (φ s) p v =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
          (fun x : ℝ × S.M => φ x.1 x.2) (s, p) ((0 : ℝ), v)
      have hcomp : φ s = (fun x : ℝ × S.M => φ x.1 x.2) ∘ (fun q : S.M => (s, q)) := rfl
      rw [hcomp]
      have hmd1 := hsm.mdifferentiable (by simp) (s, p)
      have hmd2 : MDifferentiableAt 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun q : S.M => (s, q)) p :=
        ((contMDiff_const (I := 𝓘(ℝ, Coord5)) (c := s)).prodMk (contMDiff_id (n := ∞))).mdifferentiable (by simp) p
      have hchain := congrArg (fun L => L v) (mfderiv_comp p hmd1 hmd2)
      have hprod := mfderiv_prodMk (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
        (f := fun _ : S.M => s) (g := id) (x := p)
        mdifferentiableAt_const mdifferentiableAt_id
      have hdir : mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun q : S.M => (s, q)) p v =
          ((0 : ℝ), (v : Coord5)) := by
        change (mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun x : S.M => (s, id x)) p) v = _
        rw [hprod, mfderiv_const, mfderiv_id]
        rfl
      change _ = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun x : ℝ × S.M => φ x.1 x.2) (s, p)
        (mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) (fun q : S.M => (s, q)) p v) at hchain
      rw [hchain, hdir]
      rfl
    rw [heq]
    exact h2.continuous
  let ψ : ℝ → ℝ := fun s =>
    S.g.form (φ s p) (S.timeOrient.field (φ s p))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (φ s) p v)
  have hψ_cont : Continuous ψ := by
    have hφp : Continuous (fun s => φ s p) :=
      (hsm.comp (contMDiff_id.prodMk contMDiff_const)).continuous
    exact S.g.toPseudoRiemannianMetric.continuous_pair hφp (S.timeOrient.continuous.comp hφp) hpush_cont
  have hψ_ne : ∀ s : ℝ, ψ s ≠ 0 := fun s =>
    form_ne_zero_of_timelike S (φ s p) (S.timeOrient.timelike (φ s p)) (by rw [hisom]; exact htime)
  have hψ0 : ψ 0 < 0 := by
    have hgen : ∀ (f : S.M → S.M), f = id →
        S.g.form (f p) (S.timeOrient.field (f p))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v) < 0 := by
      rintro _ rfl; simpa [mfderiv_id] using hf
    exact hgen (φ 0) (funext h0)
  have hneg : ∀ s : ℝ, ψ s < 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₁, hs₁⟩ := hnot
    have hs₁_pos : 0 < ψ s₁ := lt_of_le_of_ne hs₁ (hψ_ne s₁).symm
    have hconn := isPreconnected_univ (α := ℝ)
    have h0_mem : (0 : ℝ) ∈ ψ '' Set.univ :=
      (hconn.image ψ hψ_cont.continuousOn).Icc_subset
        ⟨0, trivial, rfl⟩ ⟨s₁, trivial, rfl⟩ ⟨hψ0.le, hs₁_pos.le⟩
    obtain ⟨s₂, _, hs₂⟩ := h0_mem
    exact hψ_ne s₂ hs₂
  exact hneg τ

/-- `S.stationFlow s` preserves `S.exterior`. -/
theorem stationFlow_mem_exterior (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) : S.stationFlow s p ∈ S.exterior := by
  have hrad : ∀ x : Coord5, spatialRadius (timeShift5 s x) = spatialRadius x := fun x => by
    simp [spatialRadius, timeShift5]
  have hend : ∀ q ∈ S.endRegion, S.stationFlow s q ∈ S.endRegion := by
    rintro q ⟨x, hx, rfl⟩
    rw [← S.endChart_station s x hx]
    exact ⟨timeShift5 s x, by change S.R_end < spatialRadius (timeShift5 s x); rw [hrad]; exact hx, rfl⟩
  have hchron : ∀ a b, S.timeOrient.Chronological a b →
      S.timeOrient.Chronological (S.stationFlow s a) (S.stationFlow s b) := by
    intro a b hab
    induction hab with
    | single h =>
      obtain ⟨c, hc⟩ := h
      refine Relation.TransGen.single ⟨⟨c.start, c.finish, c.ordered,
        fun t => S.stationFlow s (c.curve t), by simp [c.start_eq], by simp [c.finish_eq],
        fun t ht => ((S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt.comp t
          (c.smooth t ht))⟩, ?_⟩
      refine ⟨(S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id)).comp_contMDiffOn hc.1, fun t ht => ?_⟩
      have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => S.stationFlow s (c.curve τ)) t =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (c.curve t)
            (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t) := by
        unfold curveVelocity
        have h1 := (S.station_smooth.comp ((contMDiff_const (c := s)).prodMk contMDiff_id)).mdifferentiable (by simp) (c.curve t)
        have h2 := (c.smooth t ht).mdifferentiableAt (by simp)
        exact congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t h1 h2)
      rw [hvel, S.station_isom]
      exact ⟨(hc.2 t ht).1,
        isometry_homotopy_preserves_future S S.station_smooth S.station_zero S.station_isom s
          (c.curve t) (hc.2 t ht).1 (hc.2 t ht).2⟩
    | tail _ h ih =>
      exact ih.trans (by
        obtain ⟨c, hc⟩ := h
        refine Relation.TransGen.single ⟨⟨c.start, c.finish, c.ordered,
          fun t => S.stationFlow s (c.curve t), by simp [c.start_eq], by simp [c.finish_eq],
          fun t ht => ((S.station_smooth.comp ((contMDiff_const (c := s)).prodMk contMDiff_id)).contMDiffAt.comp t
            (c.smooth t ht))⟩, ?_⟩
        refine ⟨(S.station_smooth.comp ((contMDiff_const (c := s)).prodMk contMDiff_id)).comp_contMDiffOn hc.1, fun t ht => ?_⟩
        have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => S.stationFlow s (c.curve τ)) t =
            mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (c.curve t)
              (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t) := by
          unfold curveVelocity
          have h1 := (S.station_smooth.comp ((contMDiff_const (c := s)).prodMk contMDiff_id)).mdifferentiable (by simp) (c.curve t)
          have h2 := (c.smooth t ht).mdifferentiableAt (by simp)
          exact congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t h1 h2)
        rw [hvel, S.station_isom]
        exact ⟨(hc.2 t ht).1,
          isometry_homotopy_preserves_future S S.station_smooth S.station_zero S.station_isom s
            (c.curve t) (hc.2 t ht).1 (hc.2 t ht).2⟩)
  rcases hp with ⟨⟨q₁, hq₁, hc₁⟩, ⟨q₂, hq₂, hc₂⟩⟩
  exact ⟨⟨S.stationFlow s q₁, hend q₁ hq₁, hchron p q₁ hc₁⟩,
         ⟨S.stationFlow s q₂, hend q₂ hq₂, hchron q₂ p hc₂⟩⟩

/-- `S.axialFlow θ₁ θ₂` preserves `S.exterior`. -/
theorem axialFlow_mem_exterior (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ S.exterior) : S.axialFlow θ₁ θ₂ p ∈ S.exterior := by
  have hrad : ∀ x : Coord5, spatialRadius (axialRot5 θ₁ θ₂ x) = spatialRadius x := fun x => by
    unfold spatialRadius axialRot5
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := Real.cos_sq_add_sin_sq θ₁
    have h2 := Real.cos_sq_add_sin_sq θ₂
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]
  have hend : ∀ q ∈ S.endRegion, S.axialFlow θ₁ θ₂ q ∈ S.endRegion := by
    rintro q ⟨x, hx, rfl⟩
    rw [← S.endChart_axial θ₁ θ₂ x hx]
    exact ⟨axialRot5 θ₁ θ₂ x, by change S.R_end < spatialRadius (axialRot5 θ₁ θ₂ x); rw [hrad]; exact hx, rfl⟩
  let φ : ℝ → S.M → S.M := fun τ q => S.axialFlow (τ * θ₁) (τ * θ₂) q
  have hφ_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞ (fun x : ℝ × S.M => φ x.1 x.2) := by
    have hl : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5))
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) ∞
        (fun x : ℝ × S.M => ((x.1 * θ₁, x.1 * θ₂), x.2)) :=
      (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk
        ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd
    exact S.axial_smooth.comp hl
  have hφ_0 : ∀ q, φ 0 q = q := fun q => by simp [φ, S.axial_zero]
  have hφ_isom : ∀ τ q u v, S.g.form (φ τ q)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (φ τ) q u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (φ τ) q v) = S.g.form q u v :=
    fun τ q u v => S.axial_isom (τ * θ₁) (τ * θ₂) q u v
  have hφ_1 : φ 1 = S.axialFlow θ₁ θ₂ := by funext q; simp [φ]
  have hpiece : ∀ a b, S.timeOrient.TimelikePiece a b →
      S.timeOrient.TimelikePiece (S.axialFlow θ₁ θ₂ a) (S.axialFlow θ₁ θ₂ b) := by
    rintro a b ⟨c, hc⟩
    refine ⟨⟨c.start, c.finish, c.ordered, fun t => S.axialFlow θ₁ θ₂ (c.curve t),
      by simp [c.start_eq], by simp [c.finish_eq],
      fun t ht => ((S.axial_smooth.comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id)).contMDiffAt.comp t
        (c.smooth t ht))⟩, ?_⟩
    refine ⟨(S.axial_smooth.comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id)).comp_contMDiffOn hc.1, fun t ht => ?_⟩
    have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) (fun τ => S.axialFlow θ₁ θ₂ (c.curve τ)) t =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (c.curve t)
          (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t) := by
      unfold curveVelocity
      have h1 := (S.axial_smooth.comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id)).mdifferentiable (by simp) (c.curve t)
      have h2 := (c.smooth t ht).mdifferentiableAt (by simp)
      exact congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t h1 h2)
    rw [hvel, S.axial_isom]
    refine ⟨(hc.2 t ht).1, ?_⟩
    have hfut := isometry_homotopy_preserves_future S hφ_sm hφ_0 hφ_isom 1 (c.curve t)
      (hc.2 t ht).1 (hc.2 t ht).2
    have hgen : ∀ (f : S.M → S.M), f = S.axialFlow θ₁ θ₂ →
        S.g.form (f (c.curve t)) (S.timeOrient.field (f (c.curve t)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (c.curve t)
            (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t)) < 0 →
        S.g.form (S.axialFlow θ₁ θ₂ (c.curve t)) (S.timeOrient.field (S.axialFlow θ₁ θ₂ (c.curve t)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (c.curve t)
            (curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t)) < 0 := by
      rintro _ rfl h; exact h
    exact hgen (φ 1) hφ_1 hfut
  have hchron : ∀ a b, S.timeOrient.Chronological a b →
      S.timeOrient.Chronological (S.axialFlow θ₁ θ₂ a) (S.axialFlow θ₁ θ₂ b) := by
    intro a b hab
    induction hab with
    | single h => exact Relation.TransGen.single (hpiece _ _ h)
    | tail _ h ih => exact ih.trans (Relation.TransGen.single (hpiece _ _ h))
  rcases hp with ⟨⟨q₁, hq₁, hc₁⟩, ⟨q₂, hq₂, hc₂⟩⟩
  exact ⟨⟨S.axialFlow θ₁ θ₂ q₁, hend q₁ hq₁, hchron p q₁ hc₁⟩,
         ⟨S.axialFlow θ₁ θ₂ q₂, hend q₂ hq₂, hchron q₂ p hc₂⟩⟩

/-- `S.axialFlow θ₁ θ₂` preserves `regularExterior S`. -/
theorem axialFlow_mem_regular (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {p : S.M}
    (hp : p ∈ regularExterior S) : S.axialFlow θ₁ θ₂ p ∈ regularExterior S := by
  refine ⟨axialFlow_mem_exterior S θ₁ θ₂ hp.1, fun c hc => hp.2 c ?_⟩
  have hinv := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow (-θ₁) (-θ₂)) (S.axialFlow θ₁ θ₂ p)) hc
  simp only [map_add, map_smul, map_zero, mfderiv_axialFlow_Φ₁, mfderiv_axialFlow_Φ₂] at hinv
  have hback : S.axialFlow (-θ₁) (-θ₂) (S.axialFlow θ₁ θ₂ p) = p := by
    rw [← S.axial_add, neg_add_cancel, neg_add_cancel, S.axial_zero]
  generalize S.axialFlow (-θ₁) (-θ₂) (S.axialFlow θ₁ θ₂ p) = q at hinv hback
  subst hback
  exact hinv

/-- `S.stationFlow s` preserves `regularExterior S`. -/
theorem stationFlow_mem_regular (S : SmoothVacuumBlackHoleExterior) (s : ℝ) {p : S.M}
    (hp : p ∈ regularExterior S) : S.stationFlow s p ∈ regularExterior S := by
  refine ⟨stationFlow_mem_exterior S s hp.1, fun c hc => hp.2 c ?_⟩
  have hinv := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow (-s)) (S.stationFlow s p)) hc
  simp only [map_add, map_smul, map_zero, mfderiv_stationFlow_Φ₁, mfderiv_stationFlow_Φ₂] at hinv
  have hback : S.stationFlow (-s) (S.stationFlow s p) = p := by
    rw [← S.station_add, neg_add_cancel, S.station_zero]
  generalize S.stationFlow (-s) (S.stationFlow s p) = q at hinv hback
  subst hback
  exact hinv

/-- If `v ≠ 0` is orthogonal to four orthonormal spacelike vectors `e : Fin 4 → T_p M`, then
`g(v, v) < 0`. -/
theorem form_lt_zero_of_orth_four_orthonormal (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    (e : Fin 4 → TangentSpace 𝓘(ℝ, Coord5) p)
    (he : ∀ i j : Fin 4, S.g.form p (e i) (e j) = if i = j then 1 else 0)
    {v : TangentSpace 𝓘(ℝ, Coord5) p} (hv0 : v ≠ 0)
    (hv_orth : ∀ i : Fin 4, S.g.form p v (e i) = 0) :
    S.g.form p v v < 0 := by
  obtain ⟨t, ht, _⟩ := S.g.index_one p
  let t' : TangentSpace 𝓘(ℝ, Coord5) p := t - ∑ i : Fin 4, S.g.form p t (e i) • e i
  have ht'_orth : ∀ j : Fin 4, S.g.form p t' (e j) = 0 := by
    intro j
    simp only [t', map_sub, map_sum, map_smul, _root_.sub_apply,
      FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
      smul_eq_mul, he]
    simp [Finset.sum_ite_eq']
  have ht'_neg : S.g.form p t' t' < 0 := by
    have hsum_orth : S.g.form p t' (∑ i : Fin 4, S.g.form p t (e i) • e i) = 0 := by
      simp [map_sum, map_smul, ht'_orth]
    have h1 : S.g.form p t' t' = S.g.form p t' t := by
      conv_lhs => rw [show t' = t - ∑ i : Fin 4, S.g.form p t (e i) • e i from rfl]
      rw [map_sub, hsum_orth, sub_zero]
    rw [h1, S.g.symmetric]
    simp only [t', map_sub, map_sum, map_smul, smul_eq_mul, ht]
    have hnn : 0 ≤ ∑ i : Fin 4, S.g.form p t (e i) * S.g.form p t (e i) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  let α : ℝ := Real.sqrt (-S.g.form p t' t')
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  let N : TangentSpace 𝓘(ℝ, Coord5) p := α⁻¹ • t'
  have hN : S.g.form p N N = -1 := by
    simp only [N, map_smul, _root_.smul_apply, smul_eq_mul]
    have hsq : α ^ 2 = -S.g.form p t' t' := Real.sq_sqrt (by linarith)
    field_simp [hα.ne']
    linarith
  have hN_orth : ∀ i : Fin 4, S.g.form p N (e i) = 0 := by
    intro i; simp [N, ht'_orth i]
  let c : ℝ := -S.g.form p N v
  let w : TangentSpace 𝓘(ℝ, Coord5) p := v - c • N
  have hwN : S.g.form p N w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul, hN, c]; ring
  have hwe : ∀ i : Fin 4, S.g.form p w (e i) = 0 := by
    intro i; simp only [w, map_sub, map_smul, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hv_orth i, hN_orth i, mul_zero, sub_zero]
  have hlin : LinearIndependent ℝ (Fin.cons N e : Fin 5 → TangentSpace 𝓘(ℝ, Coord5) p) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hf0 : f 0 = 0 := by
      have h := congrArg (S.g.form p N) hf
      rw [map_sum, map_zero, Fin.sum_univ_succ] at h
      simp only [map_smul, Fin.cons_zero, Fin.cons_succ, hN, hN_orth, smul_eq_mul,
        mul_zero, Finset.sum_const_zero, add_zero] at h
      linarith
    intro i
    refine Fin.cases hf0 (fun j => ?_) i
    have h := congrArg (S.g.form p (e j)) hf
    have hNj : S.g.form p (e j) N = 0 := by rw [S.g.symmetric]; exact hN_orth j
    rw [map_sum, map_zero, Fin.sum_univ_succ] at h
    simp only [map_smul, Fin.cons_zero, Fin.cons_succ, hNj, he, smul_eq_mul,
      mul_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hspan : Submodule.span ℝ (Set.range (Fin.cons N e)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
    change 5 = Module.finrank ℝ (Fin 5 → ℝ)
    simp
  have hw_zero : w = 0 := by
    apply S.g.eq_of_form_eq
    intro z
    have hz : z ∈ Submodule.span ℝ (Set.range (Fin.cons N e)) := by rw [hspan]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hz
    obtain ⟨f, rfl⟩ := hz
    rw [Finsupp.sum, map_sum, map_zero, _root_.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero]; rw [S.g.symmetric, hwN, mul_zero]
    · simp only [Fin.cons_succ]; rw [hwe j, mul_zero]
  have hv_eq : v = c • N := sub_eq_zero.mp hw_zero
  have hc_ne : c ≠ 0 := by
    intro hc0; rw [hc0, zero_smul] at hv_eq; exact hv0 hv_eq
  have hcc : ∀ w : TangentSpace 𝓘(ℝ, Coord5) p,
      S.g.form p (c • w) (c • w) = c * (c * S.g.form p w w) := fun w => by
    rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hv_eq, hcc N, hN]
  nlinarith [sq_pos_of_ne_zero hc_ne]

/-- Lorentzian normal bound on the Weyl lapse squared:
at any `p ∈ regularExterior S` and unit timelike vector `N` orthogonal to `Φ₁ p, Φ₂ p`,
`c2.w.lapseSq (c2.orbitMap p) ≤ (S.g.form p (S.T p) N) ^ 2`. -/
theorem lapseSq_le_sq_form_normal (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (c2 : GlobalWeylMapData S c1) {p : S.M} (hp : p ∈ regularExterior S)
    {N : TangentSpace 𝓘(ℝ, Coord5) p} (hN : S.g.form p N N = -1)
    (hN1 : S.g.form p N (S.Φ₁ p) = 0) (hN2 : S.g.form p N (S.Φ₂ p) = 0) :
    c2.w.lapseSq (c2.orbitMap p) ≤ (S.g.form p (S.T p) N) ^ 2 := by
  have hy_pos : 0 < (c2.orbitMap p).1 := (c2.orbitMap_pos_iff p hp.1).2 hp.2
  have hsym := c2.chart.symmetry (c2.orbitMap p) hy_pos.le
  have harea := c2.chart.area (c2.orbitMap p) hy_pos
  have hang := (c2.angularPos (c2.orbitMap p) hy_pos).2
  have hlapse := (WeylMap.lapseSq_eq_schurLapse hy_pos hsym harea hang).2.2
  let G := S.killingGram p
  have hGsym : Gᵀ = G := killingGram_symm S p
  have hG21 : G 2 1 = G 1 2 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hGsym 1) 2
  have hG10 : G 1 0 = G 0 1 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hGsym 0) 1
  have hG20 : G 2 0 = G 0 2 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hGsym 0) 2
  have hang_S : WeylMap.angularDet G = WeylMap.angularDet (c2.w.g (c2.orbitMap p)) := by
    rw [c2.gram_pullback p hp.1]
    rcases c2.basis_std_or_swap with hB | hB
    · rw [hB]
      simp [G, WeylMap.angularDet, killingBasisMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hB]
      simp [G, WeylMap.angularDet, killingBasisMatrix, Bridges.angularSwapMat,
        Matrix.mul_apply, Fin.sum_univ_three, hG21]
      ring
  have hschur_eq : WeylMap.schurLapse (c2.w.g (c2.orbitMap p)) = WeylMap.schurLapse G := by
    rw [WeylMap.schurLapse_eq_neg_det_div hsym hang.ne',
      WeylMap.schurLapse_eq_neg_det_div hGsym (hang_S ▸ hang.ne'),
      det_gram_eq S c1 c2 hp.1, hang_S]
  rw [hlapse, hschur_eq]
  have hang_S_pos : 0 < WeylMap.angularDet G := by linarith
  let D := WeylMap.angularDet G
  let c1_coeff : ℝ := -(G 2 2 * G 0 1 - G 1 2 * G 0 2) / D
  let c2_coeff : ℝ := -(-G 1 2 * G 0 1 + G 1 1 * G 0 2) / D
  let v : TangentSpace 𝓘(ℝ, Coord5) p := S.T p + c1_coeff • S.Φ₁ p + c2_coeff • S.Φ₂ p
  have hgv : S.g.form p v v = -WeylMap.schurLapse G := by
    have h00 : S.g.form p (S.T p) (S.T p) = G 0 0 := rfl
    have h01 : S.g.form p (S.T p) (S.Φ₁ p) = G 0 1 := rfl
    have h02 : S.g.form p (S.T p) (S.Φ₂ p) = G 0 2 := rfl
    have h10 : S.g.form p (S.Φ₁ p) (S.T p) = G 0 1 := by rw [S.g.symmetric]; rfl
    have h20 : S.g.form p (S.Φ₂ p) (S.T p) = G 0 2 := by rw [S.g.symmetric]; rfl
    have h11 : S.g.form p (S.Φ₁ p) (S.Φ₁ p) = G 1 1 := rfl
    have h12 : S.g.form p (S.Φ₁ p) (S.Φ₂ p) = G 1 2 := rfl
    have h21 : S.g.form p (S.Φ₂ p) (S.Φ₁ p) = G 1 2 := by rw [S.g.symmetric]; rfl
    have h22 : S.g.form p (S.Φ₂ p) (S.Φ₂ p) = G 2 2 := rfl
    have hD_def : D = G 1 1 * G 2 2 - G 1 2 * G 1 2 := by
      simp only [D, WeylMap.angularDet, hG21]
    simp only [v, map_add, map_smul, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, h00, h01, h02, h10, h20, h11, h12, h21, h22]
    rw [WeylMap.schurLapse_eq_neg_det_div hGsym hang_S_pos.ne', Matrix.det_fin_three, hG10, hG20, hG21]
    dsimp only [c1_coeff, c2_coeff, D]
    have hDne : D ≠ 0 := hang_S_pos.ne'
    have hD_ang : WeylMap.angularDet G = D := rfl
    rw [hD_ang]
    field_simp [hDne]
    rw [hD_def]
    ring
  let a := S.g.form p (S.T p) N
  let u : TangentSpace 𝓘(ℝ, Coord5) p := v + a • N
  have huN : S.g.form p N u = 0 := by
    have hNT : S.g.form p N (S.T p) = a := S.g.symmetric p N (S.T p)
    simp only [u, v, map_add, map_smul, smul_eq_mul, hNT, hN1, hN2, hN]
    ring
  have hu_nonneg : 0 ≤ S.g.form p u u := by
    by_cases hu0 : u = 0
    · simp [hu0]
    · exact (unit_timelike_orth_posDef S p hN huN hu0).le
  have hgu : S.g.form p u u = S.g.form p v v + a ^ 2 := by
    have hvN : S.g.form p v N = a := by
      have h1N : S.g.form p (S.Φ₁ p) N = 0 := by rw [S.g.symmetric]; exact hN1
      have h2N : S.g.form p (S.Φ₂ p) N = 0 := by rw [S.g.symmetric]; exact hN2
      simp only [v, map_add, map_smul, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, h1N, h2N, mul_zero, add_zero, a]
    have hNv : S.g.form p N v = a := by rw [S.g.symmetric]; exact hvN
    simp only [u, map_add, map_smul, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, hvN, hNv, hN]
    ring
  linarith

/-! ## Section 3: General Schur-Complement Pullback of `c2.hodge_on_chart` -/

/-- Exact 2D Hodge-star covariance under a diffeomorphism pulling back `Q₀` to `Q = Jᵀ Q₀ J`. -/
theorem hodgeStar_pullback_point {Q₀ Q J : WeylMap.BaseMat}
    (hQ₀ : WeylMap.IsPosDef2 Q₀) (hQ : WeylMap.IsPosDef2 Q)
    (hJdet : J.det ≠ 0) (hpull : Jᵀ * Q₀ * J = Q)
    (df₀ : Fin 2 → ℝ) (df : Fin 2 → ℝ)
    (hdf : ∀ a : Fin 2, df a = ∑ b : Fin 2, J b a * df₀ b) :
    let hs₀ : Fin 2 → ℝ := fun a => match a with
      | 0 => -Real.sqrt Q₀.det * (Q₀⁻¹ 1 0 * df₀ 0 + Q₀⁻¹ 1 1 * df₀ 1)
      | 1 =>  Real.sqrt Q₀.det * (Q₀⁻¹ 0 0 * df₀ 0 + Q₀⁻¹ 0 1 * df₀ 1)
    let hs : Fin 2 → ℝ := fun a => match a with
      | 0 => -Real.sqrt Q.det * (Q⁻¹ 1 0 * df 0 + Q⁻¹ 1 1 * df 1)
      | 1 =>  Real.sqrt Q.det * (Q⁻¹ 0 0 * df 0 + Q⁻¹ 0 1 * df 1)
    ∀ a : Fin 2, hs a = (if 0 < J.det then (1 : ℝ) else -1) * ∑ b : Fin 2, J b a * hs₀ b := by
  intro hs₀ hs a
  have hQdet_eq : Q.det = J.det ^ 2 * Q₀.det := by
    rw [← hpull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsqrtQ : Real.sqrt Q.det = |J.det| * Real.sqrt Q₀.det := by
    rw [hQdet_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hQ₀_sym : Q₀ 1 0 = Q₀ 0 1 := hQ₀.entry_symm
  have hq00 : Q 0 0 = J 0 0 ^ 2 * Q₀ 0 0 + 2 * J 0 0 * J 1 0 * Q₀ 0 1 + J 1 0 ^ 2 * Q₀ 1 1 := by
    have := congr_fun (congr_fun hpull.symm 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hQ₀_sym] at this
    linarith
  have hq01 : Q 0 1 = J 0 0 * J 0 1 * Q₀ 0 0 + (J 0 0 * J 1 1 + J 1 0 * J 0 1) * Q₀ 0 1 +
      J 1 0 * J 1 1 * Q₀ 1 1 := by
    have := congr_fun (congr_fun hpull.symm 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hQ₀_sym] at this
    linarith
  have hq11 : Q 1 1 = J 0 1 ^ 2 * Q₀ 0 0 + 2 * J 0 1 * J 1 1 * Q₀ 0 1 + J 1 1 ^ 2 * Q₀ 1 1 := by
    have := congr_fun (congr_fun hpull.symm 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hQ₀_sym] at this
    linarith
  have hJdet_exp : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have hsign : |J.det| / J.det = if 0 < J.det then (1 : ℝ) else -1 := by
    split_ifs with hpos
    · rw [abs_of_pos hpos, div_self hpos.ne']
    · have hneg : J.det < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hJdet
      rw [abs_of_neg hneg, neg_div, div_self hneg.ne]
  have hd₀_pos : 0 < Q₀.det := hQ₀.det_pos
  have hd₀_ne : Q₀.det ≠ 0 := hd₀_pos.ne'
  have hs₀_ne : Real.sqrt Q₀.det ≠ 0 := (Real.sqrt_pos.mpr hd₀_pos).ne'
  have hdf0 := hdf 0
  have hdf1 := hdf 1
  simp only [Fin.sum_univ_two] at hdf0 hdf1
  have hJd : J 0 0 * J 1 1 - J 0 1 * J 1 0 ≠ 0 := hJdet_exp ▸ hJdet
  fin_cases a
  · simp only [Fin.zero_eta, hs, hs₀, Fin.sum_univ_two, hQ.inv_entry_10, hQ.inv_entry_11,
      hQ₀.inv_entry_10, hQ₀.inv_entry_11, hQ₀.inv_entry_00, hQ₀.inv_entry_01,
      hsqrtQ, hdf0, hdf1, ← hsign]
    rw [hQdet_eq, hq00, hq01, hJdet_exp]
    field_simp [hd₀_ne, hs₀_ne, hJd]
    ring
  · simp only [Fin.mk_one, hs, hs₀, Fin.sum_univ_two, hQ.inv_entry_00, hQ.inv_entry_01,
      hQ₀.inv_entry_10, hQ₀.inv_entry_11, hQ₀.inv_entry_00, hQ₀.inv_entry_01,
      hsqrtQ, hdf0, hdf1, ← hsign]
    rw [hQdet_eq, hq01, hq11, hJdet_exp]
    field_simp [hd₀_ne, hs₀_ne, hJd]
    ring

/-- Schur-complement 2D base metric of a smooth 2D section `σ : Plane → S.M` at `z ∈ Plane`. -/
def sectionSchurMetric (S : SmoothVacuumBlackHoleExterior) (σ : Plane → S.M) (z : Plane) :
    WeylMap.BaseMat :=
  let dσ : Fin 2 → TangentSpace 𝓘(ℝ, Coord5) (σ z) :=
    fun α => mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α)
  let K : Fin 3 → TangentSpace 𝓘(ℝ, Coord5) (σ z) := ![S.T (σ z), S.Φ₁ (σ z), S.Φ₂ (σ z)]
  let gBase : WeylMap.BaseMat := Matrix.of fun α β => S.g.form (σ z) (dσ α) (dσ β)
  let C : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i α => S.g.form (σ z) (K i) (dσ α)
  gBase - Cᵀ * (S.killingGram (σ z))⁻¹ * C

/-- **General Schur-complement pullback of `c2.hodge_on_chart`**:
for any smooth 2D section `σ : Plane → S.M` on a connected open set `U ⊆ Plane` landing in
`regularExterior S` whose Schur-complement quotient metric `q_σ := sectionSchurMetric S σ` is
positive definite and continuous on `U`, there is a single constant sign `sgn ∈ {1, -1}` on `U`
such that `(y, x) := c2.orbitMap ∘ σ` is smooth on `U` and satisfies
`∂_a x = sgn * hodgeStar q_σ y a` everywhere on `U`. -/
theorem hodge_pullback_general (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (c2 : GlobalWeylMapData S c1) {U : Set Plane} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {σ : Plane → S.M} (hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ U)
    (hσ_reg : ∀ z ∈ U, σ z ∈ regularExterior S)
    (hq_pos : ∀ z ∈ U, WeylMap.IsPosDef2 (sectionSchurMetric S σ z))
    (hq_cont : ∀ a b, ContinuousOn (fun z => sectionSchurMetric S σ z a b) U) :
    let y : Plane → ℝ := fun z => (c2.orbitMap (σ z)).1
    let x : Plane → ℝ := fun z => (c2.orbitMap (σ z)).2
    let q : Plane → WeylMap.BaseMat := sectionSchurMetric S σ
    ContDiffOn ℝ ∞ (c2.orbitMap ∘ σ) U ∧
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∀ z ∈ U, ∀ a : Fin 2,
      WeylMap.partialP a x z = sgn * WeylMap.hodgeStar q y z a := by
  intro y x q
  have hmaps_reg : MapsTo σ U {p ∈ S.exterior | 0 < (c2.orbitMap p).1} := fun z hz =>
    ⟨(hσ_reg z hz).1, (c2.orbitMap_pos_iff (σ z) (hσ_reg z hz).1).2 (hσ_reg z hz).2⟩
  have hcomp_mdiff : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (c2.orbitMap ∘ σ) U :=
    c2.orbitMap_smooth_regular.comp hσ_sm hmaps_reg
  have hcomp_smooth : ContDiffOn ℝ ∞ (c2.orbitMap ∘ σ) U := hcomp_mdiff.contDiffOn
  have hreg_open : IsOpen (regularExterior S) := by
    have hopen_ext := isOpen_exterior S
    have hcont : ContinuousOn (fun p => (c2.orbitMap p).1) S.exterior :=
      continuous_fst.comp_continuousOn c2.orbitMap_continuous
    have heq : regularExterior S = S.exterior ∩ (fun p => (c2.orbitMap p).1) ⁻¹' Set.Ioi 0 := by
      ext p; simp only [regularExterior, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (c2.orbitMap_pos_iff p h1).2 h2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, (c2.orbitMap_pos_iff p h1).1 h2⟩⟩
    rw [heq]
    exact hcont.isOpen_inter_preimage hopen_ext isOpen_Ioi
  -- Pointwise Hodge relation with local sign and nonvanishing `hodgeStar q y z`
  have hlocal : ∀ z ∈ U, ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      (∀ a : Fin 2, WeylMap.partialP a x z = sgn * WeylMap.hodgeStar q y z a) ∧
      (WeylMap.hodgeStar q y z 0 ≠ 0 ∨ WeylMap.hodgeStar q y z 1 ≠ 0) := by
    intro z hz
    have hreg : σ z ∈ regularExterior S := hσ_reg z hz
    let b : c1.B_reg := c1.proj (σ z)
    obtain ⟨c, hbc⟩ := c1.atlas b
    let zc : Plane := c.chart b
    have hzc : zc ∈ c.chart.target := c.chart.map_source hbc
    have hsec_reg : c.sec zc ∈ regularExterior S := c.sec_mem zc hzc
    have hproj_eq : c1.proj (c.sec zc) = c1.proj (σ z) := by
      rw [c.proj_sec zc hzc, c.chart.left_inv hbc]
    obtain ⟨s₀, θ₁₀, θ₂₀, hfiber⟩ := (c1.proj_fiber_eq (c.sec zc) hsec_reg (σ z) hreg).1 hproj_eq
    let F : (Slot → ℝ) → S.M := circularChartMap S c.sec
    let v₀ : Slot → ℝ := fun s => match s with
      | .inl 0 => zc.1 | .inl 1 => zc.2 | .inr 0 => s₀ | .inr 1 => θ₁₀ | .inr 2 => θ₂₀
    have hFv₀ : F v₀ = σ z := hfiber
    -- Smoothness of `F` at `v₀`
    have hF_at : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) ∞ F v₀ := by
      have hproj_base : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Plane) ∞
          (fun v : Slot → ℝ => (v (Sum.inl 0), v (Sum.inl 1))) v₀ :=
        ((contDiff_apply ℝ (fun _ : Slot => ℝ) (Sum.inl 0)).prodMk
          (contDiff_apply ℝ (fun _ : Slot => ℝ) (Sum.inl 1))).contDiffAt.contMDiffAt
      have hsec_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ c.sec (v₀ (.inl 0), v₀ (.inl 1)) :=
        c.sec_smooth.contMDiffAt (c.chart.open_target.mem_nhds hzc)
      have h1 := hsec_at.comp v₀ hproj_base
      have h2 := S.axial_smooth.contMDiffAt.comp v₀
        ((((contDiff_apply ℝ (fun _ : Slot => ℝ) (.inr 1)).contDiffAt.contMDiffAt).prodMk
          ((contDiff_apply ℝ (fun _ : Slot => ℝ) (.inr 2)).contDiffAt.contMDiffAt)).prodMk h1)
      exact S.station_smooth.contMDiffAt.comp v₀
        ((contDiff_apply ℝ (fun _ : Slot => ℝ) (.inr 0)).contDiffAt.contMDiffAt.prodMk h2)
    -- Smoothness of `c.chart ∘ c1.proj` at `σ z`
    have hproj_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ (c.chart ∘ c1.proj) (σ z) :=
      (contMDiffAt_of_mem_maximalAtlas c.chart_mem hbc).comp (σ z)
        (c1.proj_smooth.contMDiffAt (hreg_open.mem_nhds hreg))
    -- Transport `DF` and prove all four properties via `rintro _ rfl`
    have hDF_all : ∀ (p : S.M) (hp : F v₀ = p),
        let DF : (Slot → ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p :=
          hp ▸ mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) F v₀
        Function.Bijective DF ∧
        (∀ i j : Slot, S.g.form p (DF (Pi.single i 1)) (DF (Pi.single j 1)) =
          WeylMap.blockMetric c.q (fun w => S.killingGram (c.sec w)) zc i j) ∧
        (∀ k : Fin 3, DF (Pi.single (.inr k) 1) = ![S.T p, S.Φ₁ p, S.Φ₂ p] k) ∧
        (ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ (c.chart ∘ c1.proj) p →
          ∀ u : Slot → ℝ, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) (c.chart ∘ c1.proj) p (DF u) =
            (u (.inl 0), u (.inl 1))) := by
      rintro _ rfl
      dsimp only
      refine ⟨c.local_diffeo zc hzc s₀ θ₁₀ θ₂₀, c.metric_pullback zc hzc s₀ θ₁₀ θ₂₀, ?_, ?_⟩
      · intro k
        have hline : ∀ i : Slot,
            mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) F v₀ (Pi.single i 1) =
              mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => F (v₀ + τ • Pi.single i 1)) 0 (1 : ℝ) := by
          intro i
          have hlin_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Slot → ℝ)
              (fun τ : ℝ => v₀ + τ • Pi.single i 1) 0 :=
            (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt (n := ∞) |>.contMDiffAt.mdifferentiableAt (by simp)
          have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Slot → ℝ)) (I'' := 𝓘(ℝ, Coord5))
            0 (by simpa using hF_at.mdifferentiableAt (by simp)) hlin_md
          have hderiv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Slot → ℝ) (fun τ : ℝ => v₀ + τ • Pi.single i 1) 0 (1 : ℝ) =
              Pi.single i 1 := by
            rw [mfderiv_eq_fderiv]
            have hfd : HasFDerivAt (fun τ : ℝ => v₀ + τ • Pi.single i 1)
                ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i 1)) 0 := by
              have h0 := (hasFDerivAt_const (𝕜 := ℝ) v₀ (0 : ℝ)).add
                ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)))
              rwa [zero_add] at h0
            rw [hfd.fderiv]
            change (1 : ℝ) • Pi.single i (1 : ℝ) = Pi.single i (1 : ℝ)
            exact one_smul _ _
          have h1 := congrArg (fun L => L (1 : ℝ)) hcomp
          change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => F (v₀ + τ • Pi.single i 1)) 0 (1 : ℝ) =
            mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) F (v₀ + (0 : ℝ) • Pi.single i 1)
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Slot → ℝ) (fun τ : ℝ => v₀ + τ • Pi.single i 1) 0 (1 : ℝ)) at h1
          rw [hderiv] at h1
          have hgen0 : ∀ (w : Slot → ℝ) (hw : v₀ + (0 : ℝ) • Pi.single i 1 = w),
              mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => F (v₀ + τ • Pi.single i 1)) 0 (1 : ℝ) =
                mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) F (v₀ + (0 : ℝ) • Pi.single i 1) (Pi.single i 1) →
              mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) F w (Pi.single i 1) =
                mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => F (v₀ + τ • Pi.single i 1)) 0 (1 : ℝ) := by
            rintro _ rfl h; exact h.symm
          exact hgen0 v₀ (by simp) h1
        change mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) F v₀ (Pi.single (Sum.inr k) 1) =
          ![S.T (F v₀), S.Φ₁ (F v₀), S.Φ₂ (F v₀)] k
        rw [hline (.inr k)]
        fin_cases k
        · change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => F (v₀ + τ • Pi.single (Sum.inr 0) 1)) 0 (1 : ℝ) = S.T (F v₀)
          rw [S.T_gen (F v₀)]
          have hcurve : (fun τ : ℝ => F (v₀ + τ • Pi.single (Sum.inr 0) 1)) =
              fun τ : ℝ => S.stationFlow τ (F v₀) := by
            funext τ
            simp only [F, circularChartMap, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
              mul_one, mul_zero, add_zero, show (Sum.inl (0 : Fin 2) : Slot) ≠ Sum.inr 0 by decide,
              show (Sum.inl (1 : Fin 2) : Slot) ≠ Sum.inr 0 by decide,
              show (Sum.inr (1 : Fin 3) : Slot) ≠ Sum.inr 0 by decide,
              show (Sum.inr (2 : Fin 3) : Slot) ≠ Sum.inr 0 by decide, ↓reduceIte]
            rw [← S.station_add, add_comm]
          rw [hcurve]; rfl
        · change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => F (v₀ + τ • Pi.single (Sum.inr 1) 1)) 0 (1 : ℝ) = S.Φ₁ (F v₀)
          rw [S.Φ₁_gen (F v₀)]
          have hcurve : (fun τ : ℝ => F (v₀ + τ • Pi.single (Sum.inr 1) 1)) =
              fun τ : ℝ => S.axialFlow τ 0 (F v₀) := by
            funext τ
            simp only [F, circularChartMap, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
              mul_one, mul_zero, add_zero, show (Sum.inl (0 : Fin 2) : Slot) ≠ Sum.inr 1 by decide,
              show (Sum.inl (1 : Fin 2) : Slot) ≠ Sum.inr 1 by decide,
              show (Sum.inr (0 : Fin 3) : Slot) ≠ Sum.inr 1 by decide,
              show (Sum.inr (2 : Fin 3) : Slot) ≠ Sum.inr 1 by decide, ↓reduceIte]
            rw [← S.flow_comm, ← S.axial_add, add_comm (v₀ (.inr 1)) τ, zero_add]
          rw [hcurve]; rfl
        · change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun τ : ℝ => F (v₀ + τ • Pi.single (Sum.inr 2) 1)) 0 (1 : ℝ) = S.Φ₂ (F v₀)
          rw [S.Φ₂_gen (F v₀)]
          have hcurve : (fun τ : ℝ => F (v₀ + τ • Pi.single (Sum.inr 2) 1)) =
              fun τ : ℝ => S.axialFlow 0 τ (F v₀) := by
            funext τ
            simp only [F, circularChartMap, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
              mul_one, mul_zero, add_zero, show (Sum.inl (0 : Fin 2) : Slot) ≠ Sum.inr 2 by decide,
              show (Sum.inl (1 : Fin 2) : Slot) ≠ Sum.inr 2 by decide,
              show (Sum.inr (0 : Fin 3) : Slot) ≠ Sum.inr 2 by decide,
              show (Sum.inr (1 : Fin 3) : Slot) ≠ Sum.inr 2 by decide, ↓reduceIte]
            rw [← S.flow_comm, ← S.axial_add, add_comm (v₀ (.inr 2)) τ, zero_add]
          rw [hcurve]; rfl
      · intro hproj_F u
        have hbase_eq : (c.chart ∘ c1.proj) ∘ F =ᶠ[𝓝 v₀]
            fun v : Slot → ℝ => (v (Sum.inl 0), v (Sum.inl 1)) := by
          have hopen_v : IsOpen ((fun v : Slot → ℝ => (v (Sum.inl 0), v (Sum.inl 1))) ⁻¹' c.chart.target) :=
            c.chart.open_target.preimage
              ((continuous_apply (Sum.inl 0 : Slot)).prodMk (continuous_apply (Sum.inl 1 : Slot)))
          filter_upwards [hopen_v.mem_nhds hzc] with v hv
          simp only [Function.comp_apply, F, circularChartMap]
          have hsm : c.sec (v (.inl 0), v (.inl 1)) ∈ regularExterior S := c.sec_mem _ hv
          have hax_reg := axialFlow_mem_regular S (v (.inr 1)) (v (.inr 2)) hsm
          rw [c1.proj_station _ _ hax_reg, c1.proj_axial _ _ _ hsm, c.proj_sec _ hv, c.chart.right_inv hv]
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, Slot → ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Plane))
          v₀ (hproj_F.mdifferentiableAt (by simp)) (hF_at.mdifferentiableAt (by simp))
        have h1 := congrArg (fun L => L u) hcomp
        change mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Plane) ((c.chart ∘ c1.proj) ∘ F) v₀ u =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) (c.chart ∘ c1.proj) (F v₀)
            (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) F v₀ u) at h1
        change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) (c.chart ∘ c1.proj) (F v₀)
            (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) F v₀ u) = (u (.inl 0), u (.inl 1))
        rw [← h1, mfderiv_eq_fderiv]
        let projL : (Slot → ℝ) →L[ℝ] Plane :=
          (ContinuousLinearMap.proj (Sum.inl 0 : Slot)).prod (ContinuousLinearMap.proj (Sum.inl 1 : Slot))
        have hfd : fderiv ℝ ((c.chart ∘ c1.proj) ∘ F) v₀ = projL := by
          rw [hbase_eq.fderiv_eq]; exact projL.hasFDerivAt.fderiv
        rw [hfd]
        rfl
    let DF : (Slot → ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) (σ z) :=
      hFv₀ ▸ mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) F v₀
    obtain ⟨hDF_bij, hDF_metric, hDF_inr, hdproj_DF_raw⟩ := hDF_all (σ z) hFv₀
    have hdproj_DF : ∀ u : Slot → ℝ,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) (c.chart ∘ c1.proj) (σ z) (DF u) =
          (u (.inl 0), u (.inl 1)) := hdproj_DF_raw hproj_at
    have hgram_eq : S.killingGram (c.sec zc) = S.killingGram (σ z) := by
      rw [← hfiber, killingGram_station, killingGram_axial]
    -- Bilinear expansion of `S.g.form (σ z) (DF u) (DF w)`
    have hDF_bilin : ∀ u w : Slot → ℝ,
        S.g.form (σ z) (DF u) (DF w) =
          (∑ α : Fin 2, ∑ β : Fin 2, c.q zc α β * u (.inl α) * w (.inl β)) +
          (∑ i : Fin 3, ∑ j : Fin 3, S.killingGram (σ z) i j * u (.inr i) * w (.inr j)) := by
      intro u w
      have hu : u = ∑ s : Slot, u s • Pi.single s (1 : ℝ) := by
        ext s; simp [Finset.sum_apply, Pi.single_apply]
      have hw : w = ∑ t : Slot, w t • Pi.single t (1 : ℝ) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu, hw]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        _root_.smul_apply, smul_eq_mul]
      have hmet : ∀ s t : Slot,
          S.g.form (σ z) (DF (Pi.single s 1)) (DF (Pi.single t 1)) =
            WeylMap.blockMetric c.q (fun w => S.killingGram (c.sec w)) zc s t := hDF_metric
      simp_rw [hmet]
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_sum_type, WeylMap.blockMetric, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hgram_eq]
      congr 1
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    -- Local orbit transition `Φ := (c.chart ∘ c1.proj) ∘ σ`
    let Φ : Plane → Plane := (c.chart ∘ c1.proj) ∘ σ
    have hΦ_at : ContDiffAt ℝ ∞ Φ z :=
      (hproj_at.comp z (hσ_sm.contMDiffAt (hU_open.mem_nhds hz))).contDiffAt
    -- Jacobian `J` of `Φ` at `z`: `J b α = (fderiv ℝ Φ z (dir α))_b`
    let J : WeylMap.BaseMat := Matrix.of fun b α =>
      match b with
      | 0 => (fderiv ℝ Φ z (dir α)).1
      | 1 => (fderiv ℝ Φ z (dir α)).2
    -- Express `∂_α σ z = DF (u_α)` and prove `Jᵀ * c.q zc * J = q z`
    have hpull : Jᵀ * c.q zc * J = q z := by
      have hex_u : ∀ α : Fin 2, ∃ u : Slot → ℝ,
          DF u = mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α) :=
        fun α => hDF_bij.2 _
      choose u hu using hex_u
      have hu_inl : ∀ α b : Fin 2, u α (.inl b) = J b α := by
        intro α b
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Plane))
          z (hproj_at.mdifferentiableAt (by simp)) ((hσ_sm.contMDiffAt (hU_open.mem_nhds hz)).mdifferentiableAt (by simp))
        have h1 := congrArg (fun L => L (dir α)) hcomp
        change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) Φ z (dir α) =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) (c.chart ∘ c1.proj) (σ z)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α)) at h1
        rw [← hu α, hdproj_DF (u α), mfderiv_eq_fderiv] at h1
        fin_cases b
        · exact congrArg Prod.fst h1.symm
        · exact congrArg Prod.snd h1.symm
      let G := S.killingGram (σ z)
      have hGdet : G.det < 0 := (S.regular_orbit_gram (σ z) hreg.1 hreg.2).2
      have hGdet_ne : G.det ≠ 0 := hGdet.ne
      have hGsym : Gᵀ = G := killingGram_symm S (σ z)
      let C : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i α =>
        S.g.form (σ z) (![S.T (σ z), S.Φ₁ (σ z), S.Φ₂ (σ z)] i)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α))
      have hCu : ∀ i : Fin 3, ∀ α : Fin 2, C i α = ∑ j : Fin 3, G i j * u α (.inr j) := by
        intro i α
        change S.g.form (σ z) (![S.T (σ z), S.Φ₁ (σ z), S.Φ₂ (σ z)] i)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α)) = _
        rw [← hDF_inr i, ← hu α, hDF_bilin]
        have hzero1 : ∀ α' β' : Fin 2,
            c.q zc α' β' * (Pi.single (M := fun _ : Slot => ℝ) (Sum.inr i) (1 : ℝ) (Sum.inl α')) *
            u α (Sum.inl β') = 0 := fun α' β' => by
          simp
        simp only [hzero1, Finset.sum_const_zero, zero_add]
        have hsingle : ∀ k : Fin 3,
            (∑ j : Fin 3, G k j * (Pi.single (M := fun _ : Slot => ℝ) (Sum.inr i) (1 : ℝ) (Sum.inr k)) * u α (.inr j)) =
              if k = i then ∑ j : Fin 3, G i j * u α (.inr j) else 0 := by
          intro k
          split_ifs with hk
          · subst hk; simp
          · simp [hk]
        calc ∑ k : Fin 3, ∑ j : Fin 3,
              G k j * (Pi.single (M := fun _ : Slot => ℝ) (Sum.inr i) (1 : ℝ) (Sum.inr k)) * u α (.inr j)
            = ∑ k : Fin 3, if k = i then ∑ j : Fin 3, G i j * u α (.inr j) else 0 :=
                Finset.sum_congr rfl fun k _ => hsingle k
          _ = ∑ j : Fin 3, G i j * u α (.inr j) := by simp
      have hu_inr : ∀ α : Fin 2, ∀ k : Fin 3, u α (.inr k) = ∑ i : Fin 3, G⁻¹ k i * C i α := by
        intro α k
        have hmul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hGdet_ne)
        calc u α (.inr k)
            = ∑ j : Fin 3, (1 : Mat) k j * u α (.inr j) := by
                simp [Matrix.one_apply]
          _ = ∑ j : Fin 3, (∑ i : Fin 3, G⁻¹ k i * G i j) * u α (.inr j) := by
                simp_rw [← Matrix.mul_apply, hmul]
          _ = ∑ i : Fin 3, G⁻¹ k i * (∑ j : Fin 3, G i j * u α (.inr j)) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
          _ = ∑ i : Fin 3, G⁻¹ k i * C i α := by simp_rw [← hCu]
      ext α β
      simp only [q, sectionSchurMetric, Matrix.sub_apply, Matrix.of_apply]
      have hbase_eq : S.g.form (σ z)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir β)) =
          (Jᵀ * c.q zc * J) α β + (Cᵀ * G⁻¹ * C) α β := by
        rw [← hu α, ← hu β, hDF_bilin]
        congr 1
        · simp only [Matrix.mul_apply, Matrix.transpose_apply, hu_inl]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
        · simp only [Matrix.mul_apply, Matrix.transpose_apply]
          have h1 : (∑ i : Fin 3, ∑ j : Fin 3, G i j * u α (.inr i) * u β (.inr j)) =
              ∑ j : Fin 3, C j α * u β (.inr j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hGj : ∑ i : Fin 3, G i j * u α (.inr i) = C j α := by
              rw [hCu j α]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hGij : G i j = G j i := by
                simpa [Matrix.transpose_apply] using congr_fun (congr_fun hGsym j) i
              rw [hGij]
            rw [← Finset.sum_mul, hGj]
          rw [h1]
          simp_rw [hu_inr β, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      change (Jᵀ * c.q zc * J) α β =
        S.g.form (σ z) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir α))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ z (dir β)) - (Cᵀ * G⁻¹ * C) α β
      linarith
    -- Pull back `c2.hodge_on_chart c` through `Φ`
    have hq_z : WeylMap.IsPosDef2 (q z) := hq_pos z hz
    have hqc_z : WeylMap.IsPosDef2 (c.q zc) := c.q_pos zc hzc
    have hJdet_ne : J.det ≠ 0 := by
      intro h0
      have hd : (q z).det = J.det ^ 2 * (c.q zc).det := by
        rw [← hpull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
      rw [h0] at hd
      linarith [hq_z.det_pos]
    obtain ⟨σ_c, hσ_c_sign, hchart_eq⟩ := c2.hodge_on_chart c
    have hzc_eq := hchart_eq zc hzc
    let yc : Plane → ℝ := fun w => (c2.weylOnB (c.chart.symm w)).1
    let xc : Plane → ℝ := fun w => (c2.weylOnB (c.chart.symm w)).2
    have hweyl_cont : ContDiffAt ℝ ∞ (c2.weylOnB ∘ c.chart.symm) zc := by
      -- `c2.weylOnB ∘ c.chart.symm = c2.orbitMap ∘ c.sec` on `c.chart.target`
      have heq_f : c2.weylOnB ∘ c.chart.symm =ᶠ[𝓝 zc] c2.orbitMap ∘ c.sec := by
        filter_upwards [c.chart.open_target.mem_nhds hzc] with w hw
        simp only [Function.comp_apply]
        rw [c2.weylOnB_eq (c.sec w) (c.sec_mem w hw), c.proj_sec w hw]
      have hmaps_c : MapsTo c.sec c.chart.target {p ∈ S.exterior | 0 < (c2.orbitMap p).1} :=
        fun w hw => ⟨(c.sec_mem w hw).1, (c2.orbitMap_pos_iff _ (c.sec_mem w hw).1).2 (c.sec_mem w hw).2⟩
      have hsm_c : ContDiffAt ℝ ∞ (c2.orbitMap ∘ c.sec) zc :=
        ((c2.orbitMap_smooth_regular.comp c.sec_smooth hmaps_c).contMDiffAt
          (c.chart.open_target.mem_nhds hzc)).contDiffAt
      exact hsm_c.congr_of_eventuallyEq heq_f
    -- Local identity `(y, x) = (yc, xc) ∘ Φ` near `z`
    have hyx_eq : (fun w => (y w, x w)) =ᶠ[𝓝 z] (fun w => (yc (Φ w), xc (Φ w))) := by
      have hopen_pre : IsOpen {w ∈ U | c1.proj (σ w) ∈ c.chart.source} := by
        have hcont : ContinuousOn (c1.proj ∘ σ) U :=
          c1.proj_smooth.continuousOn.comp hσ_sm.continuousOn (fun w hw => hσ_reg w hw)
        exact hcont.isOpen_inter_preimage hU_open c.chart.open_source
      filter_upwards [hopen_pre.mem_nhds ⟨hz, hbc⟩] with w ⟨hwU, hwc⟩
      simp only [y, x, yc, xc, Φ, Function.comp_apply]
      rw [c2.weylOnB_eq (σ w) (hσ_reg w hwU), c.chart.left_inv hwc]
    have hy_eq : y =ᶠ[𝓝 z] yc ∘ Φ := hyx_eq.mono fun w hw => congrArg Prod.fst hw
    have hx_eq : x =ᶠ[𝓝 z] xc ∘ Φ := hyx_eq.mono fun w hw => congrArg Prod.snd hw
    have hΦ_z : Φ z = zc := rfl
    have hdy_chain : ∀ a : Fin 2, WeylMap.partialP a y z =
        ∑ b : Fin 2, J b a * WeylMap.partialP b yc zc := by
      intro a
      rw [WeylMap.partialP_congr hy_eq]
      have hd1 : DifferentiableAt ℝ yc (Φ z) :=
        (contDiff_fst.contDiffAt.comp zc hweyl_cont).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ Φ z := hΦ_at.differentiableAt (by simp)
      change fderiv ℝ (yc ∘ Φ) z (dir a) = _
      rw [fderiv_comp z hd1 hd2, ContinuousLinearMap.comp_apply]
      have hvec : fderiv ℝ Φ z (dir a) = J 0 a • dir 0 + J 1 a • dir 1 := by
        ext <;> simp [J, dir]
      rw [hvec, map_add, map_smul, map_smul, Fin.sum_univ_two]
      simp [WeylMap.partialP, hΦ_z, smul_eq_mul]
    have hdx_chain : ∀ a : Fin 2, WeylMap.partialP a x z =
        ∑ b : Fin 2, J b a * WeylMap.partialP b xc zc := by
      intro a
      rw [WeylMap.partialP_congr hx_eq]
      have hd1 : DifferentiableAt ℝ xc (Φ z) :=
        (contDiff_snd.contDiffAt.comp zc hweyl_cont).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ Φ z := hΦ_at.differentiableAt (by simp)
      change fderiv ℝ (xc ∘ Φ) z (dir a) = _
      rw [fderiv_comp z hd1 hd2, ContinuousLinearMap.comp_apply]
      have hvec : fderiv ℝ Φ z (dir a) = J 0 a • dir 0 + J 1 a • dir 1 := by
        ext <;> simp [J, dir]
      rw [hvec, map_add, map_smul, map_smul, Fin.sum_univ_two]
      simp [WeylMap.partialP, hΦ_z, smul_eq_mul]
    -- Apply `hodgeStar_pullback_point`
    let sgn_J : ℝ := if 0 < J.det then 1 else -1
    have hsgn_J_sq : sgn_J * sgn_J = 1 := by dsimp [sgn_J]; split_ifs <;> norm_num
    let sgn : ℝ := σ_c * sgn_J
    have hsgn_sign : sgn = 1 ∨ sgn = -1 := by
      rcases hσ_c_sign with rfl | rfl <;> dsimp [sgn, sgn_J] <;> split_ifs <;> simp
    have hhs := hodgeStar_pullback_point hqc_z hq_z hJdet_ne hpull
      (fun b => WeylMap.partialP b yc zc) (fun a => WeylMap.partialP a y z) hdy_chain
    have hdx_eq : ∀ a : Fin 2, WeylMap.partialP a x z = sgn * WeylMap.hodgeStar q y z a := by
      intro a
      rw [hdx_chain a]
      have hxc_b : ∀ b : Fin 2, WeylMap.partialP b xc zc = σ_c * WeylMap.hodgeStar c.q yc zc b :=
        hzc_eq.2.1
      simp_rw [hxc_b]
      have hhs_a : WeylMap.hodgeStar q y z a = sgn_J * ∑ b : Fin 2, J b a * WeylMap.hodgeStar c.q yc zc b := by
        fin_cases a
        · simpa [WeylMap.hodgeStar, sgn_J] using hhs 0
        · simpa [WeylMap.hodgeStar, sgn_J] using hhs 1
      rw [hhs_a]
      dsimp only [sgn]
      calc ∑ b : Fin 2, J b a * (σ_c * WeylMap.hodgeStar c.q yc zc b)
          = σ_c * ∑ b : Fin 2, J b a * WeylMap.hodgeStar c.q yc zc b := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = σ_c * (sgn_J * sgn_J) * ∑ b : Fin 2, J b a * WeylMap.hodgeStar c.q yc zc b := by
              rw [hsgn_J_sq, mul_one]
        _ = σ_c * sgn_J * (sgn_J * ∑ b : Fin 2, J b a * WeylMap.hodgeStar c.q yc zc b) := by ring
    -- Nonvanishing of `hodgeStar q y z` (since `c2.hodge_on_chart` has `J(yc, xc)ᵀ (A I₂) J(yc, xc) = c.q zc`!)
    have hhs_ne : WeylMap.hodgeStar q y z 0 ≠ 0 ∨ WeylMap.hodgeStar q y z 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hdx0 : WeylMap.partialP 0 x z = 0 := by rw [hdx_eq 0, hboth.1, mul_zero]
      have hdx1 : WeylMap.partialP 1 x z = 0 := by rw [hdx_eq 1, hboth.2, mul_zero]
      -- From `hdx_chain` and `J` invertible, `partialP b xc zc = 0` for `b = 0, 1`
      have hxc_zero : ∀ b : Fin 2, WeylMap.partialP b xc zc = 0 := by
        have h0 := hdx_chain 0; rw [hdx0, Fin.sum_univ_two] at h0
        have h1 := hdx_chain 1; rw [hdx1, Fin.sum_univ_two] at h1
        have hJd : J 0 0 * J 1 1 - J 0 1 * J 1 0 ≠ 0 := by rwa [← Matrix.det_fin_two]
        intro b; fin_cases b
        · have : (J 0 0 * J 1 1 - J 0 1 * J 1 0) * WeylMap.partialP 0 xc zc = 0 := by
            linear_combination -J 1 1 * h0 + J 1 0 * h1
          exact (mul_eq_zero.mp this).resolve_left hJd
        · have : (J 0 0 * J 1 1 - J 0 1 * J 1 0) * WeylMap.partialP 1 xc zc = 0 := by
            linear_combination J 0 1 * h0 - J 0 0 * h1
          exact (mul_eq_zero.mp this).resolve_left hJd
      -- Contradicts `det (weylJacobian yc xc zc) ≠ 0` from `hzc_eq.2.2`
      have hJyc_det : (WeylMap.weylJacobian yc xc zc).det = 0 := by
        simp [WeylMap.weylJacobian, Matrix.det_fin_two, hxc_zero 0, hxc_zero 1]
      have hconf := congrArg Matrix.det hzc_eq.2.2
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hconf
      change (WeylMap.weylJacobian yc xc zc).det * _ * (WeylMap.weylJacobian yc xc zc).det = (c.q zc).det at hconf
      rw [hJyc_det, zero_mul, zero_mul] at hconf
      linarith [hqc_z.det_pos]
    exact ⟨sgn, hsgn_sign, hdx_eq, hhs_ne⟩
  -- Connectedness of `U` forces the sign `sgn ∈ {1, -1}` to be constant on `U`
  let Upos : Set Plane := {z ∈ U | ∀ a : Fin 2, WeylMap.partialP a x z = WeylMap.hodgeStar q y z a}
  let Uneg : Set Plane := {z ∈ U | ∀ a : Fin 2, WeylMap.partialP a x z = -WeylMap.hodgeStar q y z a}
  have hcover : U ⊆ Upos ∪ Uneg := by
    intro z hz
    obtain ⟨sgn, rfl | rfl, heq, _⟩ := hlocal z hz
    · exact Or.inl ⟨hz, fun a => by simpa using heq a⟩
    · exact Or.inr ⟨hz, fun a => by simpa using heq a⟩
  have hdisj : Disjoint Upos Uneg := by
    rw [Set.disjoint_left]
    intro z hzpos hzneg
    obtain ⟨_, _, _, hne⟩ := hlocal z hzpos.1
    rcases hne with h0 | h1
    · have := (hzpos.2 0).symm.trans (hzneg.2 0); exact h0 (by linarith)
    · have := (hzpos.2 1).symm.trans (hzneg.2 1); exact h1 (by linarith)
  -- Continuity of `partialP a x`, `partialP a y`, and `hodgeStar q y · a` on `U`
  have hx_sm : ContDiffOn ℝ ∞ x U := contDiff_snd.comp_contDiffOn hcomp_smooth
  have hy_sm : ContDiffOn ℝ ∞ y U := contDiff_fst.comp_contDiffOn hcomp_smooth
  have hpx_cont : ∀ a : Fin 2, ContinuousOn (WeylMap.partialP a x) U := by
    intro a
    have hfd : ContinuousOn (fderiv ℝ x) U := by
      have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ x U) U :=
        hx_sm.fderivWithin hU_open.uniqueDiffOn (by simp)
      refine h1.continuousOn.congr fun z hz => ?_
      exact (fderivWithin_of_isOpen hU_open hz).symm
    exact (ContinuousLinearMap.apply ℝ ℝ (dir a)).continuous.comp_continuousOn hfd
  have hpy_cont : ∀ a : Fin 2, ContinuousOn (WeylMap.partialP a y) U := by
    intro a
    have hfd : ContinuousOn (fderiv ℝ y) U := by
      have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ y U) U :=
        hy_sm.fderivWithin hU_open.uniqueDiffOn (by simp)
      refine h1.continuousOn.congr fun z hz => ?_
      exact (fderivWithin_of_isOpen hU_open hz).symm
    exact (ContinuousLinearMap.apply ℝ ℝ (dir a)).continuous.comp_continuousOn hfd
  have hdet_cont : ContinuousOn (fun z => (q z).det) U := by
    have heq : (fun z => (q z).det) = fun z => q z 0 0 * q z 1 1 - q z 0 1 * q z 1 0 := by
      funext z; exact Matrix.det_fin_two (q z)
    rw [heq]
    exact ((hq_cont 0 0).mul (hq_cont 1 1)).sub ((hq_cont 0 1).mul (hq_cont 1 0))
  have hhs_cont : ∀ a : Fin 2, ContinuousOn (fun z => WeylMap.hodgeStar q y z a) U := by
    intro a
    have hsqrt_cont : ContinuousOn (fun z => Real.sqrt (q z).det) U :=
      Real.continuous_sqrt.comp_continuousOn hdet_cont
    fin_cases a
    · have heq : Set.EqOn (fun z => WeylMap.hodgeStar q y z 0)
          (fun z => -Real.sqrt (q z).det *
            ((-q z 0 1 / (q z).det) * WeylMap.partialP 0 y z +
             (q z 0 0 / (q z).det) * WeylMap.partialP 1 y z)) U := by
        intro z hz
        unfold WeylMap.hodgeStar; dsimp only
        rw [(hq_pos z hz).inv_entry_10, (hq_pos z hz).inv_entry_11]
      refine (ContinuousOn.congr ?_ heq)
      exact hsqrt_cont.neg.mul
        ((((hq_cont 0 1).neg.div hdet_cont fun z hz => (hq_pos z hz).det_ne_zero).mul (hpy_cont 0)).add
         (((hq_cont 0 0).div hdet_cont fun z hz => (hq_pos z hz).det_ne_zero).mul (hpy_cont 1)))
    · have heq : Set.EqOn (fun z => WeylMap.hodgeStar q y z 1)
          (fun z => Real.sqrt (q z).det *
            ((q z 1 1 / (q z).det) * WeylMap.partialP 0 y z +
             (-q z 0 1 / (q z).det) * WeylMap.partialP 1 y z)) U := by
        intro z hz
        unfold WeylMap.hodgeStar; dsimp only
        rw [(hq_pos z hz).inv_entry_00, (hq_pos z hz).inv_entry_01]
      refine (ContinuousOn.congr ?_ heq)
      exact hsqrt_cont.mul
        ((((hq_cont 1 1).div hdet_cont fun z hz => (hq_pos z hz).det_ne_zero).mul (hpy_cont 0)).add
         (((hq_cont 0 1).neg.div hdet_cont fun z hz => (hq_pos z hz).det_ne_zero).mul (hpy_cont 1)))
  -- Both `Upos` and `Uneg` are open (as complements of each other inside open `U`, since each is relatively closed)
  have hclosed_pos : ∀ z ∈ U, z ∈ Uneg → ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Uneg := by
    intro z hzU hzneg
    have hopen_ne : IsOpen {w ∈ U | WeylMap.partialP 0 x w ≠ WeylMap.hodgeStar q y w 0 ∨
        WeylMap.partialP 1 x w ≠ WeylMap.hodgeStar q y w 1} := by
      have h0 : IsOpen {w ∈ U | WeylMap.partialP 0 x w ≠ WeylMap.hodgeStar q y w 0} := by
        have hc : ContinuousOn (fun w => WeylMap.partialP 0 x w - WeylMap.hodgeStar q y w 0) U :=
          (hpx_cont 0).sub (hhs_cont 0)
        have heq : {w ∈ U | WeylMap.partialP 0 x w ≠ WeylMap.hodgeStar q y w 0} =
            U ∩ (fun w => WeylMap.partialP 0 x w - WeylMap.hodgeStar q y w 0) ⁻¹' {0}ᶜ := by
          ext w; simp [sub_eq_zero]
        rw [heq]
        exact hc.isOpen_inter_preimage hU_open isOpen_compl_singleton
      have h1 : IsOpen {w ∈ U | WeylMap.partialP 1 x w ≠ WeylMap.hodgeStar q y w 1} := by
        have hc : ContinuousOn (fun w => WeylMap.partialP 1 x w - WeylMap.hodgeStar q y w 1) U :=
          (hpx_cont 1).sub (hhs_cont 1)
        have heq : {w ∈ U | WeylMap.partialP 1 x w ≠ WeylMap.hodgeStar q y w 1} =
            U ∩ (fun w => WeylMap.partialP 1 x w - WeylMap.hodgeStar q y w 1) ⁻¹' {0}ᶜ := by
          ext w; simp [sub_eq_zero]
        rw [heq]
        exact hc.isOpen_inter_preimage hU_open isOpen_compl_singleton
      have hunion : {w ∈ U | WeylMap.partialP 0 x w ≠ WeylMap.hodgeStar q y w 0 ∨
          WeylMap.partialP 1 x w ≠ WeylMap.hodgeStar q y w 1} =
          {w ∈ U | WeylMap.partialP 0 x w ≠ WeylMap.hodgeStar q y w 0} ∪
          {w ∈ U | WeylMap.partialP 1 x w ≠ WeylMap.hodgeStar q y w 1} := by
        ext w; simp [and_or_left]
      rw [hunion]
      exact h0.union h1
    refine ⟨_, hopen_ne, ⟨hzU, ?_⟩, fun w ⟨hwU, hne⟩ => ?_⟩
    · have hnot : z ∉ Upos := Set.disjoint_right.mp hdisj hzneg
      have : ¬ ∀ a : Fin 2, WeylMap.partialP a x z = WeylMap.hodgeStar q y z a :=
        fun h => hnot ⟨hzU, h⟩
      push Not at this
      obtain ⟨a, ha⟩ := this
      fin_cases a
      · exact Or.inl ha
      · exact Or.inr ha
    · rcases hcover hwU with hpos | hneg
      · exfalso; rcases hne with h0 | h1
        · exact h0 (hpos.2 0)
        · exact h1 (hpos.2 1)
      · exact hneg
  have hclosed_neg : ∀ z ∈ U, z ∈ Upos → ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ Upos := by
    intro z hzU hzpos
    have hopen_ne : IsOpen {w ∈ U | WeylMap.partialP 0 x w ≠ -WeylMap.hodgeStar q y w 0 ∨
        WeylMap.partialP 1 x w ≠ -WeylMap.hodgeStar q y w 1} := by
      have h0 : IsOpen {w ∈ U | WeylMap.partialP 0 x w ≠ -WeylMap.hodgeStar q y w 0} := by
        have hc : ContinuousOn (fun w => WeylMap.partialP 0 x w + WeylMap.hodgeStar q y w 0) U :=
          (hpx_cont 0).add (hhs_cont 0)
        have heq : {w ∈ U | WeylMap.partialP 0 x w ≠ -WeylMap.hodgeStar q y w 0} =
            U ∩ (fun w => WeylMap.partialP 0 x w + WeylMap.hodgeStar q y w 0) ⁻¹' {0}ᶜ := by
          ext w; simp [add_eq_zero_iff_eq_neg]
        rw [heq]
        exact hc.isOpen_inter_preimage hU_open isOpen_compl_singleton
      have h1 : IsOpen {w ∈ U | WeylMap.partialP 1 x w ≠ -WeylMap.hodgeStar q y w 1} := by
        have hc : ContinuousOn (fun w => WeylMap.partialP 1 x w + WeylMap.hodgeStar q y w 1) U :=
          (hpx_cont 1).add (hhs_cont 1)
        have heq : {w ∈ U | WeylMap.partialP 1 x w ≠ -WeylMap.hodgeStar q y w 1} =
            U ∩ (fun w => WeylMap.partialP 1 x w + WeylMap.hodgeStar q y w 1) ⁻¹' {0}ᶜ := by
          ext w; simp [add_eq_zero_iff_eq_neg]
        rw [heq]
        exact hc.isOpen_inter_preimage hU_open isOpen_compl_singleton
      have hunion : {w ∈ U | WeylMap.partialP 0 x w ≠ -WeylMap.hodgeStar q y w 0 ∨
          WeylMap.partialP 1 x w ≠ -WeylMap.hodgeStar q y w 1} =
          {w ∈ U | WeylMap.partialP 0 x w ≠ -WeylMap.hodgeStar q y w 0} ∪
          {w ∈ U | WeylMap.partialP 1 x w ≠ -WeylMap.hodgeStar q y w 1} := by
        ext w; simp [and_or_left]
      rw [hunion]
      exact h0.union h1
    refine ⟨_, hopen_ne, ⟨hzU, ?_⟩, fun w ⟨hwU, hne⟩ => ?_⟩
    · have hnot : z ∉ Uneg := Set.disjoint_left.mp hdisj hzpos
      have : ¬ ∀ a : Fin 2, WeylMap.partialP a x z = -WeylMap.hodgeStar q y z a :=
        fun h => hnot ⟨hzU, h⟩
      push Not at this
      obtain ⟨a, ha⟩ := this
      fin_cases a
      · exact Or.inl ha
      · exact Or.inr ha
    · rcases hcover hwU with hpos | hneg
      · exact hpos
      · exfalso; rcases hne with h0 | h1
        · exact h0 (hneg.2 0)
        · exact h1 (hneg.2 1)
  have hUpos_open : IsOpen Upos := isOpen_iff_forall_mem_open.mpr fun z hz =>
    let ⟨V, hVo, hzV, hVsub⟩ := hclosed_neg z hz.1 hz
    ⟨V, hVsub, hVo, hzV⟩
  have hUneg_open : IsOpen Uneg := isOpen_iff_forall_mem_open.mpr fun z hz =>
    let ⟨V, hVo, hzV, hVsub⟩ := hclosed_pos z hz.1 hz
    ⟨V, hVsub, hVo, hzV⟩
  refine ⟨hcomp_smooth, ?_⟩
  obtain ⟨z₀, hz₀⟩ := hU_conn.nonempty
  rcases hcover hz₀ with hz₀pos | hz₀neg
  · refine ⟨1, Or.inl rfl, fun z hz a => ?_⟩
    have hUneg_empty : (U ∩ Uneg).Nonempty → False := fun hne => by
      have hne' := hU_conn.isPreconnected Upos Uneg hUpos_open hUneg_open hcover ⟨z₀, hz₀, hz₀pos⟩ hne
      obtain ⟨w, _, hwpos, hwneg⟩ := hne'
      exact Set.disjoint_left.mp hdisj hwpos hwneg
    rcases hcover hz with hpos | hneg
    · simpa using hpos.2 a
    · exact False.elim (hUneg_empty ⟨z, hz, hneg⟩)
  · refine ⟨-1, Or.inr rfl, fun z hz a => ?_⟩
    have hUpos_empty : (U ∩ Upos).Nonempty → False := fun hne => by
      have hne' := hU_conn.isPreconnected Upos Uneg hUpos_open hUneg_open hcover hne ⟨z₀, hz₀, hz₀neg⟩
      obtain ⟨w, _, hwpos, hwneg⟩ := hne'
      exact Set.disjoint_left.mp hdisj hwpos hwneg
    rcases hcover hz with hpos | hneg
    · exact False.elim (hUpos_empty ⟨z, hz, hpos⟩)
    · simpa using hneg.2 a

/-! ## Section 4: Transferring Intrinsic `S.vacuum` to `Asymptotics.ricci5 = 0` -/

/-- Any stationary-equivariant smooth local diffeomorphism `F : Coord5 → S.M` on `endDomain R₀`
pulls back the intrinsic vacuum equation `S.vacuum` to `Asymptotics.ricci5 = 0` on `ext4 R₀`. -/
theorem ricci5_eq_zero_of_vacuum_localDiffeo (S : SmoothVacuumBlackHoleExterior)
    {F : Coord5 → S.M} {R₀ : ℝ}
    (hF_sm : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ F (endDomain R₀))
    (hF_stat : ∀ s x, R₀ < spatialRadius x → F (timeShift5 s x) = S.stationFlow s (F x))
    (hF_diffeo : ∀ x ∈ endDomain R₀, Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x)) :
    let g5 : Coord5 → Matrix (Fin 5) (Fin 5) ℝ := fun x i j =>
      S.g.form (F x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single j 1))
    ∀ Z ∈ Asymptotics.ext4 R₀,
      Asymptotics.ricci5 (fun W => g5 (Asymptotics.embed4 W)) Z = 0 := by
  intro g5 Z hZ
  have hopen5 : IsOpen (endDomain R₀) := Asymptotics.isOpen_endDomain R₀
  let x₀ : Coord5 := Asymptotics.embed4 Z
  have hx₀ : x₀ ∈ endDomain R₀ := by
    change R₀ < spatialRadius (Asymptotics.embed4 Z)
    have hrad : spatialRadius (Asymptotics.embed4 Z) = Asymptotics.rad4 Z := by
      unfold spatialRadius Asymptotics.rad4 Asymptotics.embed4
      congr 1; simp [Fin.sum_univ_four]
    rw [hrad]; exact hZ
  -- Build a local smooth chart `c ∈ maximalAtlas` with `c.symm = F` near `x₀`
  let e : OpenPartialHomeomorph S.M Coord5 := chartAt Coord5 (F x₀)
  have he_mem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M :=
    IsManifold.chart_mem_maximalAtlas (F x₀)
  have hFx₀_e : F x₀ ∈ e.source := mem_chart_source Coord5 (F x₀)
  let φ : Coord5 → Coord5 := e ∘ F
  have hφ_at : ∀ y ∈ endDomain R₀, F y ∈ e.source →
      ContDiffAt ℝ ∞ φ y ∧ Function.Bijective (fderiv ℝ φ y) := by
    intro y hy hFy_e
    have hsm : ContDiffAt ℝ ∞ φ y :=
      ((contMDiffAt_of_mem_maximalAtlas he_mem hFy_e).comp y
        (hF_sm.contMDiffAt (hopen5.mem_nhds hy))).contDiffAt
    refine ⟨hsm, ?_⟩
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5))
      y ((contMDiffAt_of_mem_maximalAtlas he_mem hFy_e).mdifferentiableAt (by simp))
      ((hF_sm.contMDiffAt (hopen5.mem_nhds hy)).mdifferentiableAt (by simp))
    have he_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) e (F y)) := by
      obtain ⟨A, hA⟩ := AtlasChart.deriv_invertible e he_mem hFy_e
      rw [← hA]; exact A.bijective
    have hmf_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) φ y) := by
      change Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (e ∘ F) y)
      rw [hcomp]
      exact he_bij.comp (hF_diffeo y hy)
    rw [mfderiv_eq_fderiv] at hmf_bij
    have hleft := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ y)).bijective
    have hright := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.bijective
    have hcomp3 := hleft.comp (hmf_bij.comp hright)
    convert hcomp3 using 1
    funext v
    simp
  obtain ⟨hφ_sm, hφ_bij⟩ := hφ_at x₀ hx₀ hFx₀_e
  let L : Coord5 ≃L[ℝ] Coord5 :=
    (LinearEquiv.ofBijective (fderiv ℝ φ x₀).toLinearMap hφ_bij).toContinuousLinearEquiv
  have hφ_strict : HasStrictFDerivAt φ (L : Coord5 →L[ℝ] Coord5) x₀ :=
    hφ_sm.hasStrictFDerivAt (by simp)
  let ψ : OpenPartialHomeomorph Coord5 Coord5 := hφ_strict.toOpenPartialHomeomorph φ
  have hx₀_ψ : x₀ ∈ ψ.source := hφ_strict.mem_toOpenPartialHomeomorph_source
  -- Restrict `ψ` to `W := ψ.source ∩ endDomain R₀ ∩ F ⁻¹' e.source`
  let W : Set Coord5 := ψ.source ∩ endDomain R₀ ∩ F ⁻¹' e.source
  have hW_open : IsOpen W := by
    have hF_cont : ContinuousOn F (endDomain R₀) := hF_sm.continuousOn
    have h1 : IsOpen (endDomain R₀ ∩ F ⁻¹' e.source) :=
      hF_cont.isOpen_inter_preimage hopen5 e.open_source
    have heq : W = ψ.source ∩ (endDomain R₀ ∩ F ⁻¹' e.source) := by
      ext x; simp [W, and_assoc]
    rw [heq]
    exact ψ.open_source.inter h1
  have hx₀_W : x₀ ∈ W := ⟨⟨hx₀_ψ, hx₀⟩, hFx₀_e⟩
  let ψW : OpenPartialHomeomorph Coord5 Coord5 := ψ.restrOpen W hW_open
  have hψW_source : ψW.source = W := by
    simp [ψW, W, Set.inter_assoc]
  have hx₀_ψW : x₀ ∈ ψW.source := by rw [hψW_source]; exact hx₀_W
  have hψW_toFun : ∀ y ∈ ψW.source, ψW y = φ y := fun _ _ => rfl
  let c : OpenPartialHomeomorph S.M Coord5 := e.trans ψW.symm
  have hFx₀_c : F x₀ ∈ c.source := by
    change F x₀ ∈ e.source ∧ e (F x₀) ∈ ψW.target
    refine ⟨hFx₀_e, ?_⟩
    have := ψW.map_source hx₀_ψW
    simpa [hψW_toFun x₀ hx₀_ψW, φ] using this
  have hc_symm_eq : ∀ y ∈ c.target, c.symm y = F y := by
    intro y hy
    have hyW : y ∈ ψW.source := hy.1
    rw [hψW_source] at hyW
    have h1 : ψW y = e (F y) := hψW_toFun y (by rw [hψW_source]; exact hyW)
    change e.symm (ψW y) = F y
    rw [h1, e.left_inv hyW.2]
  have hc_target_sub : c.target ⊆ endDomain R₀ := fun y hy => by
    have hyW : y ∈ ψW.source := hy.1
    rw [hψW_source] at hyW
    exact hyW.1.2
  have hc_mem : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c ?_ ?_
    · -- `c = ψW.symm ∘ e` is `ContMDiffOn ∞` on `c.source`
      intro p hp
      have hpe : p ∈ e.source := hp.1
      have hep_t : e p ∈ ψW.target := hp.2
      let y : Coord5 := ψW.symm (e p)
      have hy_s : y ∈ ψW.source := ψW.map_target hep_t
      have hyW : y ∈ W := hψW_source ▸ hy_s
      obtain ⟨hφ_y_sm, hφ_y_bij⟩ := hφ_at y hyW.1.2 hyW.2
      let Ly : Coord5 ≃L[ℝ] Coord5 :=
        (LinearEquiv.ofBijective (fderiv ℝ φ y).toLinearMap hφ_y_bij).toContinuousLinearEquiv
      have hφ_y_strict : HasStrictFDerivAt φ (Ly : Coord5 →L[ℝ] Coord5) y :=
        hφ_y_sm.hasStrictFDerivAt (by simp)
      have hψW_eq_φ : ψW.toFun =ᶠ[𝓝 y] φ :=
        Filter.mem_of_superset (ψW.open_source.mem_nhds hy_s) fun w hw => hψW_toFun w hw
      have hφy_eq : φ y = e p := (hψW_toFun y hy_s).symm.trans (ψW.right_inv hep_t)
      have hinv_local : ContDiffAt ℝ ∞ ψW.symm (e p) := by
        -- `ψW.symm` coincides near `e p = φ y` with the local inverse of `φ` at `y`
        let ψy := hφ_y_strict.toOpenPartialHomeomorph φ
        have hψy_at : ContDiffAt ℝ ∞ ψy.symm (φ y) :=
          hφ_y_sm.to_localInverse hφ_y_strict.hasFDerivAt (by simp)
        have heq_inv : ψW.symm =ᶠ[𝓝 (φ y)] ψy.symm := by
          have hcont_inv : ContinuousAt ψW.symm (φ y) :=
            ψW.continuousOn_symm.continuousAt (ψW.open_target.mem_nhds (hφy_eq.symm ▸ hep_t))
          have hpre : ψW.symm ⁻¹' ψy.source ∈ 𝓝 (φ y) := by
            have hy_ψy : y ∈ ψy.source := hφ_y_strict.mem_toOpenPartialHomeomorph_source
            have hy_eq : ψW.symm (φ y) = y := by
              rw [← hψW_toFun y hy_s, ψW.left_inv hy_s]
            exact hcont_inv.preimage_mem_nhds (ψy.open_source.mem_nhds (by rwa [hy_eq]))
          filter_upwards [ψW.open_target.mem_nhds (hφy_eq.symm ▸ hep_t), hpre] with z hz hzs
          have h1 : ψy (ψW.symm z) = z := by
            have hmem := ψW.map_target hz
            exact (hψW_toFun _ hmem).symm.trans (ψW.right_inv hz)
          have h2 := congrArg ψy.symm h1
          rwa [ψy.left_inv hzs] at h2
        rw [← hφy_eq]
        exact hψy_at.congr_of_eventuallyEq heq_inv
      exact (hinv_local.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas he_mem hpe)).contMDiffWithinAt
    · exact (hF_sm.mono hc_target_sub).congr fun y hy => hc_symm_eq y hy
  have hc_Fx₀ : c (F x₀) = x₀ := by
    have h1 : ψW x₀ = e (F x₀) := hψW_toFun x₀ hx₀_ψW
    change ψW.symm (e (F x₀)) = x₀
    rw [← h1, ψW.left_inv hx₀_ψW]
  -- Pullback metric in chart `c` coincides with `g5` on `c.target`
  let b : Module.Basis (Fin 5) ℝ Coord5 := Pi.basisFun ℝ (Fin 5)
  have hb_single : ∀ i : Fin 5, b i = Pi.single i 1 := fun i => by
    ext j; simp [b, Pi.basisFun_apply]
  have hmetric_eq : ∀ y ∈ c.target, ∀ i j : Fin 5,
      AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c y (b i) (b j) = g5 y i j := by
    intro y hy i j
    have hinv_eq_gen : ∀ (p : S.M) (hp_eq : F y = p) (hp : p ∈ c.source),
        ∀ v : Coord5, (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c p).inverse v =
          hp_eq ▸ mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F y v := by
      rintro _ rfl hp v
      dsimp only
      apply (AtlasChart.deriv_invertible c hc_mem hp).injective
      have hpush_v : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (F y)
          ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (F y)).inverse v) = v :=
        AtlasChart.push_field c hc_mem v hp
      rw [hpush_v]
      have hcomp_cF : c ∘ F =ᶠ[𝓝 y] id :=
        Filter.mem_of_superset (c.open_target.mem_nhds hy) fun w hw => by
          change c (F w) = w
          rw [← hc_symm_eq w hw, c.right_inv hw]
      have hcd1 := (contMDiffAt_of_mem_maximalAtlas hc_mem hp).mdifferentiableAt (by simp)
      have hcd2 := (hF_sm.contMDiffAt (hopen5.mem_nhds (hc_target_sub hy))).mdifferentiableAt (by simp)
      have hchain := congrArg (fun L => L v)
        (mfderiv_comp (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) y hcd1 hcd2)
      change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (c ∘ F) y v =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (F y) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F y v) at hchain
      rw [← hchain, mfderiv_eq_fderiv]
      have hfderiv_cF : fderiv ℝ (c ∘ F) y = ContinuousLinearMap.id ℝ Coord5 := by
        rw [hcomp_cF.fderiv_eq, fderiv_id]
      rw [hfderiv_cF]
      rfl
    have hp_mem : c.symm y ∈ c.source := c.map_target hy
    have hcs_eq : F y = c.symm y := (hc_symm_eq y hy).symm
    change S.g.form (c.symm y)
        ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (c.symm y)).inverse (b i))
        ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (c.symm y)).inverse (b j)) = g5 y i j
    rw [hinv_eq_gen (c.symm y) hcs_eq hp_mem (b i), hinv_eq_gen (c.symm y) hcs_eq hp_mem (b j),
      hb_single i, hb_single j]
    generalize hq : c.symm y = q at hcs_eq ⊢
    subst hcs_eq
    rfl
  -- `g5` is stationary: `g5 (timeShift5 s x) = g5 x`
  have hg5_stat : ∀ s : ℝ, ∀ x ∈ endDomain R₀, g5 (timeShift5 s x) = g5 x := by
    intro s x hx
    have hFeq : F ∘ timeShift5 s =ᶠ[𝓝 x] S.stationFlow s ∘ F := by
      filter_upwards [hopen5.mem_nhds hx] with w hw
      exact hF_stat s w hw
    have hmdF : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F (timeShift5 s x) :=
      (hF_sm.contMDiffAt (hopen5.mem_nhds (by
        change R₀ < spatialRadius (timeShift5 s x)
        have : spatialRadius (timeShift5 s x) = spatialRadius x := by
          simp [spatialRadius, timeShift5]
        rw [this]; exact hx))).mdifferentiableAt (by simp)
    have hmdShift : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (timeShift5 s) x :=
      (contDiff_id.add contDiff_const).contDiffAt (n := ∞) |>.contMDiffAt.mdifferentiableAt (by simp)
    have hmdStat : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (F x) :=
      (S.station_smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) (F x)
    have hmdFx : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x :=
      (hF_sm.contMDiffAt (hopen5.mem_nhds hx)).mdifferentiableAt (by simp)
    have hderiv_shift : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (timeShift5 s) x =
        ContinuousLinearMap.id ℝ Coord5 := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id x).add_const (s • Pi.single 0 1)).fderiv
    have hpush : ∀ v : Coord5,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F (timeShift5 s x) v =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (F x)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x v) := by
      intro v
      have h1 := mfderiv_comp x hmdF hmdShift
      have h2 := mfderiv_comp x hmdStat hmdFx
      rw [hFeq.mfderiv_eq] at h1
      have h3 := congrArg (fun L => L v) (h1.symm.trans h2)
      rw [hderiv_shift] at h3
      exact h3
    have hstat_eq : F (timeShift5 s x) = S.stationFlow s (F x) := hF_stat s x hx
    ext i j
    simp only [g5]
    rw [hpush (Pi.single i 1), hpush (Pi.single j 1)]
    have hgen : ∀ (q : S.M) (hq : F (timeShift5 s x) = q)
        (u v : TangentSpace 𝓘(ℝ, Coord5) (S.stationFlow s (F x))),
        S.g.form (F (timeShift5 s x)) (hq.symm ▸ u) (hq.symm ▸ v) =
          S.g.form q u v := by
      rintro _ rfl u v; rfl
    have h := hgen (S.stationFlow s (F x)) hstat_eq
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (F x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single i 1)))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (F x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single j 1)))
    have hrew : S.g.form (F (timeShift5 s x))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (F x)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single i 1)))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (F x)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single j 1))) =
        S.g.form (S.stationFlow s (F x))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (F x)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single i 1)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.stationFlow s) (F x)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F x (Pi.single j 1))) := by
      generalize F (timeShift5 s x) = q at hstat_eq ⊢
      subst hstat_eq; rfl
    rw [hrew, S.station_isom]
  -- Stationary derivative identity: `fderiv (f) y (Pi.single 0 1) = 0` for time-independent `f`
  have hfderiv_stat_zero : ∀ {f : Coord5 → ℝ} {y : Coord5},
      (∀ᶠ s in 𝓝 (0 : ℝ), f (y + s • Pi.single 0 1) = f y) →
      fderiv ℝ f y (Pi.single 0 1) = 0 := by
    intro f y hconst
    by_cases hdiff : DifferentiableAt ℝ f y
    · have h1 : HasFDerivAt (fun s : ℝ => y + s • Pi.single (0 : Fin 5) (1 : ℝ))
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single (0 : Fin 5) (1 : ℝ))) 0 := by
        have h0 := (hasFDerivAt_const (𝕜 := ℝ) y (0 : ℝ)).add
          ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (Pi.single (0 : Fin 5) (1 : ℝ)))
        rwa [zero_add] at h0
      have hdiff0 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • Pi.single 0 1) := by
        simpa using hdiff.hasFDerivAt
      have hcomp := hdiff0.comp (0 : ℝ) h1
      have h0 : HasFDerivAt (fun _ : ℝ => f y) (0 : ℝ →L[ℝ] ℝ) 0 := hasFDerivAt_const (f y) 0
      have heq := hcomp.unique (h0.congr_of_eventuallyEq hconst)
      have := congrArg (fun L => L (1 : ℝ)) heq
      simpa using this
    · rw [fderiv_zero_of_not_differentiableAt hdiff]; simp
  have hfderiv_succ_D4 : ∀ {f : Coord5 → ℝ} {W : Asymptotics.Vec4} (k : Fin 4),
      DifferentiableAt ℝ f (Asymptotics.embed4 W) →
      fderiv ℝ f (Asymptotics.embed4 W) (Pi.single k.succ 1) =
        Asymptotics.D4 k (fun X => f (Asymptotics.embed4 X)) W := by
    intro f W k hdiff
    have hcomp : HasFDerivAt (fun X => f (Asymptotics.embed4 X))
        ((fderiv ℝ f (Asymptotics.embed4 W)).comp Asymptotics.embed4CLM) W :=
      hdiff.hasFDerivAt.comp W Asymptotics.embed4CLM.hasFDerivAt
    have heq : Asymptotics.embed4 (Asymptotics.e4 k) = Pi.single k.succ 1 := by
      ext i; fin_cases k <;> fin_cases i <;> simp [Asymptotics.embed4, Asymptotics.e4]
    rw [Asymptotics.D4, hcomp.fderiv, ContinuousLinearMap.comp_apply, Asymptotics.embed4CLM_apply, heq]
  -- Unpack `S.vacuum` and evaluate `AtlasChart.ricciTensor_basis` on chart `c`
  obtain ⟨D, hmet, htor, hreg, hric⟩ := S.vacuum
  let Dfull : Fin 5 → (Coord5 → ℝ) → Coord5 → ℝ := fun a f y => fderiv ℝ f y (Pi.single a 1)
  have hconn_eq : ∀ y ∈ c.target, ∀ k i j : Fin 5,
      AtlasChart.connectionCoefficient b c D (c.symm y) k i j =
        Coordinate.christoffel Dfull g5 y k i j := by
    intro y hy k i j
    have hp : c.symm y ∈ c.source := c.map_target hy
    rw [AtlasChart.connectionCoefficient_eq_gram b S.g.toPseudoRiemannianMetric c D hmet htor hc_mem
      (c.symm y) hp k i j, c.right_inv hy]
    unfold Coordinate.christoffel
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmat : Matrix.of (fun r s => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c y (b r) (b s)) = g5 y := by
      ext r s; exact hmetric_eq y hy r s
    rw [hmat]
    have hfd : ∀ r s m : Fin 5,
        fderiv ℝ (fun w => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c w (b r) (b s)) y (b m) =
          Dfull m (fun w => g5 w r s) y := by
      intro r s m
      have heq_n : (fun w => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c w (b r) (b s)) =ᶠ[𝓝 y]
          (fun w => g5 w r s) :=
        Filter.mem_of_superset (c.open_target.mem_nhds hy) fun w hw => hmetric_eq w hw r s
      rw [heq_n.fderiv_eq, hb_single m]
    rw [hfd j a i, hfd i a j, hfd i j a]
  have hg5_sm_c : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun y => g5 y i j) c.target := by
    intro i j
    have hm := AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c hc_mem
    let eval_ij : (Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (b j)).comp (ContinuousLinearMap.apply ℝ (Coord5 →L[ℝ] ℝ) (b i))
    have h1 : ContDiffOn ℝ ∞ (eval_ij ∘ AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c) c.target :=
      eval_ij.contDiff.comp_contDiffOn hm
    exact h1.congr fun y hy => (hmetric_eq y hy i j).symm
  have hZ_target : Asymptotics.embed4 Z ∈ c.target := by
    change x₀ ∈ c.target
    rw [← hc_Fx₀]; exact c.map_source hFx₀_c
  have hopen_Z : IsOpen {W : Asymptotics.Vec4 | Asymptotics.embed4 W ∈ c.target} :=
    c.open_target.preimage Asymptotics.embed4CLM.continuous
  have hchris_eq : ∀ W, Asymptotics.embed4 W ∈ c.target → ∀ k i j : Fin 5,
      Coordinate.christoffel Dfull g5 (Asymptotics.embed4 W) k i j =
        Asymptotics.christoffel5 (fun X => g5 (Asymptotics.embed4 X)) W k i j := by
    intro W hW k i j
    unfold Asymptotics.christoffel5 Coordinate.christoffel
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hD : ∀ m r s : Fin 5,
        Dfull m (fun y => g5 y r s) (Asymptotics.embed4 W) =
          Asymptotics.D5 m (fun X => g5 (Asymptotics.embed4 X) r s) W := by
      intro m r s
      refine Fin.cases ?_ (fun m4 => ?_) m
      · rw [Asymptotics.D5_zero]
        refine hfderiv_stat_zero ?_
        filter_upwards with s_t
        have hWdom : Asymptotics.embed4 W ∈ endDomain R₀ := hc_target_sub hW
        exact congrFun (congrFun (hg5_stat s_t (Asymptotics.embed4 W) hWdom) r) s
      · rw [Asymptotics.D5_succ]
        exact hfderiv_succ_D4 m4 ((hg5_sm_c r s).contDiffAt (c.open_target.mem_nhds hW) |>.differentiableAt (by simp))
    rw [hD i j a, hD j i a, hD a i j]
  have hchris_stat : ∀ s : ℝ, ∀ y ∈ c.target, timeShift5 s y ∈ c.target → ∀ k i j : Fin 5,
      Coordinate.christoffel Dfull g5 (timeShift5 s y) k i j =
        Coordinate.christoffel Dfull g5 y k i j := by
    intro s y hy hsy k i j
    unfold Coordinate.christoffel
    have hy_dom := hc_target_sub hy
    rw [hg5_stat s y hy_dom]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hD : ∀ m r s' : Fin 5,
        Dfull m (fun w => g5 w r s') (timeShift5 s y) = Dfull m (fun w => g5 w r s') y := by
      intro m r s'
      have heq_f : ((fun w => g5 w r s') ∘ timeShift5 s) =ᶠ[𝓝 y] (fun w => g5 w r s') :=
        Filter.mem_of_superset (hopen5.mem_nhds hy_dom) fun w hw =>
          congrFun (congrFun (hg5_stat s w hw) r) s'
      have hd1 := ((hg5_sm_c r s').contDiffAt (c.open_target.mem_nhds hsy)).differentiableAt (by simp)
      have hd2 : HasFDerivAt (timeShift5 s) (ContinuousLinearMap.id ℝ Coord5) y :=
        (hasFDerivAt_id y).add_const (s • Pi.single 0 1)
      have hcomp := (hd1.hasFDerivAt.comp y hd2).fderiv
      change fderiv ℝ (fun w => g5 w r s') (timeShift5 s y) (Pi.single m 1) =
        fderiv ℝ (fun w => g5 w r s') y (Pi.single m 1)
      have h3 := congrArg (fun L => L (Pi.single m 1)) hcomp
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3
      rw [← h3, heq_f.fderiv_eq]
    rw [hD i j a, hD j i a, hD a i j]
  have hchris_diff : ∀ k i j : Fin 5,
      DifferentiableAt ℝ (fun y => Coordinate.christoffel Dfull g5 y k i j) x₀ := by
    intro k i j
    have hdet_ne : (g5 x₀).det ≠ 0 := by
        have hinv_m := AtlasChart.metricInChart_invertible
          S.g.toPseudoRiemannianMetric c hc_mem hZ_target
        intro hd0
        have hker : ∃ v : Coord5, v ≠ 0 ∧ (g5 x₀).mulVec v = 0 :=
          Matrix.exists_mulVec_eq_zero_iff.mpr hd0
        obtain ⟨v, hv0, hv⟩ := hker
        have hzero : AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c x₀ v = 0 := by
          ext w
          have hsum : AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c x₀ v w =
              ∑ r : Fin 5, ∑ s : Fin 5, v r * g5 x₀ r s * w s := by
            have hv_s : v = ∑ r : Fin 5, v r • b r := by
              ext r; simp [b, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]
            have hw_s : w = ∑ s : Fin 5, w s • b s := by
              ext s; simp [b, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [hv_s, hw_s]
            simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
              _root_.smul_apply, smul_eq_mul]
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
              rw [hmetric_eq x₀ hZ_target r s]; ring
          rw [hsum]
          have hsym : ∀ r s, g5 x₀ r s = g5 x₀ s r := fun r s => S.g.symmetric _ _ _
          have : ∑ r : Fin 5, ∑ s : Fin 5, v r * g5 x₀ r s * w s =
              ∑ s : Fin 5, ((g5 x₀).mulVec v s) * w s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by rw [hsym r s]; ring
          rw [this, hv]
          simp
        exact hv0 (hinv_m.injective (by simpa using hzero))
    have hD_at : ∀ m r s : Fin 5, ContDiffAt ℝ ∞ (fun y => Dfull m (fun w => g5 w r s) y) x₀ := by
      intro m r s
      have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (fun w => g5 w r s)) x₀ :=
        ((hg5_sm_c r s).contDiffAt (c.open_target.mem_nhds hZ_target)).fderiv_right (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single m 1)).contDiff.contDiffAt.comp x₀ hfd
    have hsum_at : ContDiffAt ℝ ∞ (fun y => Coordinate.christoffel Dfull g5 y k i j) x₀ := by
      unfold Coordinate.christoffel
      refine contDiffAt_const.mul (ContDiffAt.sum fun a _ => ?_)
      have hinv_ka : ContDiffAt ℝ ∞ (fun y => (g5 y)⁻¹ k a) x₀ :=
        TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
          (fun r s => (hg5_sm_c r s).contDiffAt (c.open_target.mem_nhds hZ_target)) hdet_ne k a
      exact hinv_ka.mul (((hD_at i j a).add (hD_at j i a)).sub (hD_at a i j))
    exact hsum_at.differentiableAt (by simp)
  ext i j
  simp only [Asymptotics.ricci5, Coordinate.ricci, Coordinate.riemann, Matrix.zero_apply]
  have hric_ij := AtlasChart.ricciTensor_basis b c hc_mem D hreg htor hFx₀_c j i
  rw [hric (F x₀)] at hric_ij
  simp only [_root_.zero_apply] at hric_ij
  have hrate_eq : ∀ a σ r s : Fin 5,
      AtlasChart.connectionCoefficientRate b c D (F x₀) a σ r s =
        Asymptotics.D5 a (fun X => Asymptotics.christoffel5 (fun W => g5 (Asymptotics.embed4 W)) X σ r s) Z := by
    intro a σ r s
    unfold AtlasChart.connectionCoefficientRate
    rw [hc_Fx₀, hb_single a]
    have heq_c : (fun y => AtlasChart.connectionCoefficient b c D (c.symm y) σ r s) =ᶠ[𝓝 x₀]
        (fun y => Coordinate.christoffel Dfull g5 y σ r s) :=
      Filter.mem_of_superset (c.open_target.mem_nhds hZ_target) fun y hy => hconn_eq y hy σ r s
    rw [heq_c.fderiv_eq]
    refine Fin.cases ?_ (fun a4 => ?_) a
    · rw [Asymptotics.D5_zero]
      refine hfderiv_stat_zero ?_
      have hcont_t : Continuous (fun s : ℝ => timeShift5 s x₀) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem0 : timeShift5 0 x₀ ∈ c.target := by simpa [timeShift5] using hZ_target
      filter_upwards [(c.open_target.preimage hcont_t).mem_nhds hmem0] with s_t hs_t
      exact hchris_stat s_t x₀ hZ_target hs_t σ r s
    · rw [Asymptotics.D5_succ]
      rw [hfderiv_succ_D4 a4 (hchris_diff σ r s)]
      have heq_Z : (fun X => Coordinate.christoffel Dfull g5 (Asymptotics.embed4 X) σ r s) =ᶠ[𝓝 Z]
          (fun X => Asymptotics.christoffel5 (fun W => g5 (Asymptotics.embed4 W)) X σ r s) :=
        Filter.mem_of_superset (hopen_Z.mem_nhds hZ_target) fun W hW => hchris_eq W hW σ r s
      unfold Asymptotics.D4
      rw [heq_Z.fderiv_eq]
  have hval_eq : ∀ σ r s : Fin 5,
      AtlasChart.connectionCoefficient b c D (F x₀) σ r s =
        Asymptotics.christoffel5 (fun W => g5 (Asymptotics.embed4 W)) Z σ r s := by
    intro σ r s
    have h1 := hconn_eq x₀ hZ_target σ r s
    rw [hc_symm_eq x₀ hZ_target] at h1
    exact h1.trans (hchris_eq Z hZ_target σ r s)
  rw [hric_ij]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hrate_eq a a j i, hrate_eq j a a i]
  simp_rw [hval_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners
