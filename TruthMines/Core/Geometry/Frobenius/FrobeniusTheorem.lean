/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TruthMines.Core.Geometry.CommutingFlows.SimultaneousRectification
public import TruthMines.Core.Geometry.Frobenius.Distribution
import TruthMines.Core.Analysis.MatrixSmoothness.Basic
import TruthMines.Core.Geometry.CommutingFlows.FlowLieDerivative

/-!
# The Frobenius Integrability Theorem for Involutive Smooth Distributions

This module proves **J. M. Lee, Theorem 19.12** (*Introduction to Smooth Manifolds*, 2nd ed.,
GTM 218, Springer, 2013, Chapter 19): a smooth rank-`k` distribution is involutive if and only if
it is completely integrable (admits flat coordinate charts around every point).

The proof proceeds in two modular steps:
1. **Projection to a commuting frame** (`exists_commuting_frame_of_involutive`,
   `exists_commuting_frame_manifold_of_involutive`): given a smooth rank-`k` involutive frame
   `V₀, …, V_{k-1}` near `x₀`, choose Hahn–Banach dual functionals `ℓ` dual to `V · x₀`, invert
   the smooth Gram matrix `A(x)_{ij} = ℓ_i(V_j(x))` on an open neighborhood `U'` of `x₀`, and
   define the projected frame `W_i(x) = ∑_r (A(x)⁻¹)_{ri} V_r(x)`. Since `ℓ_m(W_i(x)) = δ_{mi}` is
   constant on `U'`, every `ℓ_m` annihilates `[W_i, W_j]`, while involutivity places `[W_i, W_j]`
   in `span {W_r}`, forcing `[W_i, W_j] = 0`.
2. **Simultaneous rectification**: apply
   `TruthMines.Core.Geometry.CommutingFlows.exists_simultaneous_rectification` (and its
   finite-dimensional and manifold versions) to the commuting frame `W` to obtain a local `C^∞`
   flat coordinate chart straightening `D` to `(Fin k → ℝ) × {0}`.

## Main results

* `exists_commuting_frame_of_involutive`: Banach-space projection of an involutive frame to a
  commuting local frame spanning the same distribution.
* `exists_flat_chart_of_involutive`: Banach-space local flat-chart theorem (Lee, Thm. 19.12).
* `frobenius_theorem_banach`: equivalence `IsInvolutiveOn D U ↔ IsCompletelyIntegrableOn D k U`.
* `exists_flat_chart_of_involutive_of_finrank` and `exists_flat_chart_of_involutive_fin`:
  finite-dimensional model and coordinate specializations.
* `exists_commuting_frame_manifold_of_involutive`: manifold commuting-frame projection.
* `exists_flat_chart_manifold_of_involutive`: boundaryless smooth Banach manifold flat-chart
  theorem (Lee, Thm. 19.12).
* `frobenius_theorem_manifold_on` and `frobenius_theorem_manifold`: equivalence
  `IsInvolutive I D ↔ IsCompletelyIntegrable I D k` on boundaryless smooth Banach manifolds.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TruthMines.Core.Geometry.Frobenius

set_option autoImplicit false

section CommutingFrameProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Projection of an Involutive Local Frame to a Commuting Local Frame (Banach space)**
(key step of Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 19, Theorem 19.12):

Given `k` smooth vector fields `V : Fin k → E → E` on an open neighborhood `U` of `x₀` that are
linearly independent at `x₀` and satisfy `[V_i, V_j](x) ∈ span {V_r(x)}` on `U`, there exist
Hahn–Banach dual functionals `ℓ : Fin k → StrongDual ℝ E`, an open neighborhood `U' ⊆ U` of `x₀`,
and a smooth projected frame `W : Fin k → E → E` on `U'` such that:
* `ℓ m (W i x) = if m = i then 1 else 0` for all `m, i` and `x ∈ U'`;
* `W · x` is linearly independent and spans the exact same subspace as `V · x` for every `x ∈ U'`;
* `VectorField.lieBracket ℝ (W i) (W j) x = 0` for all `i, j` and `x ∈ U'`. -/
theorem exists_commuting_frame_of_involutive {k : ℕ} {V : Fin k → E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hV : ∀ i : Fin k, ContDiffOn ℝ ∞ (V i) U)
    (hind : LinearIndependent ℝ (fun i => V i x₀))
    (hinv : ∀ i j : Fin k, ∀ x ∈ U,
      VectorField.lieBracket ℝ (V i) (V j) x ∈ Submodule.span ℝ (Set.range fun r => V r x)) :
    ∃ (ℓ : Fin k → StrongDual ℝ E) (U' : Set E) (W : Fin k → E → E),
      IsOpen U' ∧ x₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ i : Fin k, ContDiffOn ℝ ∞ (W i) U') ∧
      (∀ i m : Fin k, ∀ x ∈ U', ℓ m (W i x) = if m = i then 1 else 0) ∧
      (∀ x ∈ U', LinearIndependent ℝ (fun i => W i x)) ∧
      (∀ x ∈ U', Submodule.span ℝ (Set.range fun i => W i x) =
        Submodule.span ℝ (Set.range fun r => V r x)) ∧
      (∀ i j : Fin k, ∀ x ∈ U', VectorField.lieBracket ℝ (W i) (W j) x = 0) := by
  obtain ⟨ℓ, U', hU'_open, hx₀', hU'_sub, _, hdet_U', hind_U', _⟩ :=
    exists_smooth_coeffs_of_frame hU hx₀ hV hind
  let A : E → Matrix (Fin k) (Fin k) ℝ := fun x => Matrix.of fun i j => ℓ i (V j x)
  have hA_cd : ∀ i j : Fin k, ContDiffOn ℝ ∞ (fun x => A x i j) U' := fun i j =>
    ((ℓ i).contDiff.comp_contDiffOn (hV j)).mono hU'_sub
  let W : Fin k → E → E := fun i x => ∑ r : Fin k, (A x)⁻¹ r i • V r x
  have hW_cd : ∀ i : Fin k, ContDiffOn ℝ ∞ (W i) U' := fun i =>
    ContDiffOn.sum fun r _ => by
      have hinv_cd : ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ r i) U' := fun x hx =>
        (Analysis.MatrixSmoothness.contDiffAt_inv_entry
          (fun a b => (hA_cd a b).contDiffAt (hU'_open.mem_nhds hx))
          (hdet_U' x hx) r i).contDiffWithinAt
      exact hinv_cd.smul ((hV r).mono hU'_sub)
  have hℓW : ∀ i m : Fin k, ∀ x ∈ U', ℓ m (W i x) = if m = i then 1 else 0 := by
    intro i m x hx
    have hmul := Matrix.mul_nonsing_inv (A x) (isUnit_iff_ne_zero.mpr (hdet_U' x hx))
    have hentry := congrFun (congrFun hmul m) i
    simp only [W, map_sum, map_smul, smul_eq_mul]
    calc ∑ r : Fin k, (A x)⁻¹ r i * ℓ m (V r x)
        = ∑ r : Fin k, A x m r * (A x)⁻¹ r i := by
          refine Finset.sum_congr rfl fun r _ => by simp [A, mul_comm]
      _ = (A x * (A x)⁻¹) m i := rfl
      _ = (1 : Matrix (Fin k) (Fin k) ℝ) m i := hentry
      _ = if m = i then 1 else 0 := Matrix.one_apply
  have hW_ind : ∀ x ∈ U', LinearIndependent ℝ (fun i => W i x) := by
    intro x hx
    rw [Fintype.linearIndependent_iff]
    intro c hc m
    have h0 : ℓ m (∑ i : Fin k, c i • W i x) = 0 := by rw [hc, map_zero]
    rw [map_sum] at h0
    simpa [map_smul, smul_eq_mul, hℓW _ m x hx] using h0
  have hW_span : ∀ x ∈ U', Submodule.span ℝ (Set.range fun i => W i x) =
      Submodule.span ℝ (Set.range fun r => V r x) := by
    intro x hx
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hmul := Matrix.nonsing_inv_mul (A x) (isUnit_iff_ne_zero.mpr (hdet_U' x hx))
      have hVj : ∑ i : Fin k, A x i j • W i x = V j x := by
        calc ∑ i : Fin k, A x i j • W i x
            = ∑ i : Fin k, ∑ r : Fin k, (A x i j * (A x)⁻¹ r i) • V r x := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [W, Finset.smul_sum, smul_smul]
          _ = ∑ r : Fin k, (∑ i : Fin k, (A x)⁻¹ r i * A x i j) • V r x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
          _ = ∑ r : Fin k, ((A x)⁻¹ * A x) r j • V r x := rfl
          _ = ∑ r : Fin k, (1 : Matrix (Fin k) (Fin k) ℝ) r j • V r x := by rw [hmul]
          _ = V j x := by simp [Matrix.one_apply]
      change V j x ∈ Submodule.span ℝ (Set.range fun i => W i x)
      rw [← hVj]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hW_comm : ∀ i j : Fin k, ∀ x ∈ U', VectorField.lieBracket ℝ (W i) (W j) x = 0 := by
    intro i j x hx
    -- Step 1: By involutivity of `V`, `[W i, W j] x ∈ span {V r x} = span {W r x}`.
    have hmem : VectorField.lieBracket ℝ (W i) (W j) x ∈
        Submodule.span ℝ (Set.range fun r => W r x) := by
      rw [hW_span x hx]
      exact lieBracket_mem_of_frame_involutive hU'_open
        (fun r => (hV r).mono hU'_sub) hind_U'
        (fun a b y hy => hinv a b y (hU'_sub hy))
        hU'_open Subset.rfl (hW_cd i) (hW_cd j)
        (fun y hy => by rw [← hW_span y hy]; exact Submodule.subset_span ⟨i, rfl⟩)
        (fun y hy => by rw [← hW_span y hy]; exact Submodule.subset_span ⟨j, rfl⟩) x hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    -- Step 2: For every `m`, `ℓ m (W r y)` is constant on `U'`, so `ℓ m ([W i, W j] x) = 0`.
    have hℓ_zero : ∀ m : Fin k, ℓ m (VectorField.lieBracket ℝ (W i) (W j) x) = 0 := by
      intro m
      have hderiv_zero : ∀ r : Fin k, ∀ v : E, ℓ m (fderiv ℝ (W r) x v) = 0 := by
        intro r v
        have hWr_diff : HasFDerivAt (W r) (fderiv ℝ (W r) x) x :=
          ((hW_cd r).contDiffAt (hU'_open.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
        have hcomp : HasFDerivAt (fun y => ℓ m (W r y)) ((ℓ m).comp (fderiv ℝ (W r) x)) x :=
          (ℓ m).hasFDerivAt.comp x hWr_diff
        have hconst : (fun y => ℓ m (W r y)) =ᶠ[𝓝 x] fun _ => if m = r then (1 : ℝ) else 0 :=
          Filter.eventuallyEq_of_mem (hU'_open.mem_nhds hx) fun y hy => hℓW r m y hy
        have h0 : (ℓ m).comp (fderiv ℝ (W r) x) = 0 :=
          (hcomp.congr_of_eventuallyEq hconst.symm).unique (hasFDerivAt_const _ x)
        exact congrFun (congrArg DFunLike.coe h0) v
      rw [VectorField.lieBracket, map_sub, hderiv_zero j (W i x), hderiv_zero i (W j x), sub_self]
    -- Step 3: `c m = ℓ m (∑ r, c r • W r x) = ℓ m ([W i, W j] x) = 0`.
    have hc0 : ∀ m : Fin k, c m = 0 := by
      intro m
      have h1 : ℓ m (∑ r : Fin k, c r • W r x) = 0 := by rw [hc, hℓ_zero m]
      rw [map_sum] at h1
      simpa [map_smul, smul_eq_mul, hℓW _ m x hx] using h1
    rw [← hc]
    simp [hc0]
  exact ⟨ℓ, U', W, hU'_open, hx₀', hU'_sub, hW_cd, hℓW, hW_ind, hW_span, hW_comm⟩

end CommutingFrameProjection

section BanachFrobenius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Frobenius Local Flat-Chart Theorem (Banach space)** (Lee, *Introduction to Smooth Manifolds*,
2nd ed., Ch. 19, Theorem 19.12):

Given a smooth rank-`k` involutive distribution `D` on an open set `U ⊆ E` and a point `x₀ ∈ U`,
there exist continuous linear functionals `ℓ : Fin k → StrongDual ℝ E` (defining the closed
complement `K = LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap`) and a local `C^∞` flat
coordinate chart `φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)` centered at `x₀` with cube target
`(Set.pi Set.univ fun _ => Ioo (-η) η) ×ˢ W`. -/
theorem exists_flat_chart_of_involutive {D : E → Submodule ℝ E} {k : ℕ} {U : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ U)
    (hD : IsSmoothDistributionOn D k U)
    (hinv : IsInvolutiveOn D U) :
    ∃ (ℓ : Fin k → StrongDual ℝ E)
      (φ : OpenPartialHomeomorph E ((Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap))
      (η : ℝ) (W : Set (LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap)),
      0 < η ∧ IsOpen W ∧ (0 : LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap) ∈ W ∧
      x₀ ∈ φ.source ∧ φ x₀ = (0, 0) ∧
      φ.target = (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ W ∧
      IsFlatChartOn D k U φ := by
  obtain ⟨U₁, hU₁_open, hx₀_U₁, hU₁_sub, V, hV_cd, hV_ind, hV_span⟩ := hD x₀ hx₀
  have hV_inv : ∀ i j : Fin k, ∀ x ∈ U₁,
      VectorField.lieBracket ℝ (V i) (V j) x ∈ Submodule.span ℝ (Set.range fun r => V r x) := by
    intro i j x hx
    rw [hV_span x hx]
    exact hinv U₁ hU₁_open hU₁_sub (V i) (V j) (hV_cd i) (hV_cd j)
      (fun y hy => by rw [← hV_span y hy]; exact Submodule.subset_span ⟨i, rfl⟩)
      (fun y hy => by rw [← hV_span y hy]; exact Submodule.subset_span ⟨j, rfl⟩) x hx
  obtain ⟨_, U', W_f, hU'_open, hx₀', hU'_sub, hW_cd, _, hW_ind, hW_span, hW_comm⟩ :=
    exists_commuting_frame_of_involutive hU₁_open hx₀_U₁ hV_cd (hV_ind x₀ hx₀_U₁) hV_inv
  obtain ⟨ℓ, _, φ, η, W_tr, hη, hW_open, h0W, hx₀_src, hsrc_sub, hφx₀, htgt,
    hφ_cd, hφs_cd, hsymm_deriv, _, _⟩ :=
    TruthMines.Core.Geometry.CommutingFlows.exists_simultaneous_rectification
      hU'_open hx₀' hW_cd hW_comm (hW_ind x₀ hx₀')
  refine ⟨ℓ, φ, η, W_tr, hη, hW_open, h0W, hx₀_src, hφx₀, htgt,
    hsrc_sub.trans (hU'_sub.trans hU₁_sub), hφ_cd, hφs_cd, ?_⟩
  intro x hx
  have hx' : x ∈ U' := hsrc_sub hx
  have hEq : (fun i : Fin k => fderiv ℝ (φ.symm : _ → E) (φ x) (Pi.single i 1, 0)) =
      fun i : Fin k => W_f i x := by
    ext i
    rw [hsymm_deriv i (φ x) (φ.map_source hx), φ.left_inv hx]
  rw [hEq, hW_span x hx', hV_span x (hU'_sub hx')]

/-- **The Frobenius Theorem (Banach space)** (Lee, *Introduction to Smooth Manifolds*, 2nd ed.,
Ch. 19, Theorem 19.12):

A smooth rank-`k` distribution `D` on an open subset `U` of a real Banach space `E` is involutive
if and only if it is completely integrable (admits flat coordinate charts around every point). -/
theorem frobenius_theorem_banach {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    (hD : IsSmoothDistributionOn D k U) :
    IsInvolutiveOn D U ↔ IsCompletelyIntegrableOn D k U := by
  constructor
  · intro hinv x₀ hx₀
    obtain ⟨ℓ, φ, η, W, hη, hW_open, h0W, hx₀_src, hφx₀, htgt, hflat⟩ :=
      exists_flat_chart_of_involutive hx₀ hD hinv
    exact ⟨LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap, φ, η, W,
      hη, hW_open, h0W, hx₀_src, hφx₀, htgt, hflat⟩
  · exact IsCompletelyIntegrableOn.isInvolutiveOn

end BanachFrobenius

section FiniteDimensionalFrobenius

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Frobenius Local Flat-Chart Theorem (Finite-Dimensional Model Specialization)**
(Lee, Ch. 19, Theorem 19.12):

When `E` and `F` are finite-dimensional with `finrank ℝ ((Fin k → ℝ) × F) = finrank ℝ E`, every
point `x₀ ∈ U` of a smooth rank-`k` involutive distribution `D` on open `U ⊆ E` admits a flat
coordinate chart `φ : OpenPartialHomeomorph E ((Fin k → ℝ) × F)` centered at `x₀`. -/
theorem exists_flat_chart_of_involutive_of_finrank
    {D : E → Submodule ℝ E} {k : ℕ}
    (hdim : Module.finrank ℝ ((Fin k → ℝ) × F) = Module.finrank ℝ E)
    {U : Set E} {x₀ : E} (hx₀ : x₀ ∈ U)
    (hD : IsSmoothDistributionOn D k U)
    (hinv : IsInvolutiveOn D U) :
    ∃ (φ : OpenPartialHomeomorph E ((Fin k → ℝ) × F)) (η : ℝ) (W : Set F),
      0 < η ∧ IsOpen W ∧ (0 : F) ∈ W ∧
      x₀ ∈ φ.source ∧ φ x₀ = (0, 0) ∧
      φ.target = (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ W ∧
      IsFlatChartOn D k U φ := by
  obtain ⟨U₁, hU₁_open, hx₀_U₁, hU₁_sub, V, hV_cd, hV_ind, hV_span⟩ := hD x₀ hx₀
  have hV_inv : ∀ i j : Fin k, ∀ x ∈ U₁,
      VectorField.lieBracket ℝ (V i) (V j) x ∈ Submodule.span ℝ (Set.range fun r => V r x) := by
    intro i j x hx
    rw [hV_span x hx]
    exact hinv U₁ hU₁_open hU₁_sub (V i) (V j) (hV_cd i) (hV_cd j)
      (fun y hy => by rw [← hV_span y hy]; exact Submodule.subset_span ⟨i, rfl⟩)
      (fun y hy => by rw [← hV_span y hy]; exact Submodule.subset_span ⟨j, rfl⟩) x hx
  obtain ⟨_, U', W_f, hU'_open, hx₀', hU'_sub, hW_cd, _, hW_ind, hW_span, hW_comm⟩ :=
    exists_commuting_frame_of_involutive hU₁_open hx₀_U₁ hV_cd (hV_ind x₀ hx₀_U₁) hV_inv
  obtain ⟨φ, η, W_tr, hη, hW_open, h0W, hx₀_src, hsrc_sub, hφx₀, htgt,
    hφ_cd, hφs_cd, hsymm_deriv, _⟩ :=
    TruthMines.Core.Geometry.CommutingFlows.exists_simultaneous_rectification_of_finrank
      hdim hU'_open hx₀' hW_cd hW_comm (hW_ind x₀ hx₀')
  refine ⟨φ, η, W_tr, hη, hW_open, h0W, hx₀_src, hφx₀, htgt,
    hsrc_sub.trans (hU'_sub.trans hU₁_sub), hφ_cd, hφs_cd, ?_⟩
  intro x hx
  have hx' : x ∈ U' := hsrc_sub hx
  have hEq : (fun i : Fin k => fderiv ℝ (φ.symm : _ → E) (φ x) (Pi.single i 1, 0)) =
      fun i : Fin k => W_f i x := by
    ext i
    rw [hsymm_deriv i (φ x) (φ.map_source hx), φ.left_inv hx]
  rw [hEq, hW_span x hx', hV_span x (hU'_sub hx')]

/-- **Frobenius Local Flat-Chart Theorem (Finite-Dimensional Coordinate Specialization)**
(Lee, Ch. 19, Theorem 19.12):

Every point `x₀ ∈ U` of a smooth rank-`k` involutive distribution `D` on an open subset `U` of a
finite-dimensional real normed space `E` admits a flat coordinate chart into
`(Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ)` centered at `x₀`. -/
theorem exists_flat_chart_of_involutive_fin
    {D : E → Submodule ℝ E} {k : ℕ} {U : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ U)
    (hD : IsSmoothDistributionOn D k U)
    (hinv : IsInvolutiveOn D U) :
    ∃ (φ : OpenPartialHomeomorph E ((Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ)))
      (η : ℝ) (W : Set (Fin (Module.finrank ℝ E - k) → ℝ)),
      0 < η ∧ IsOpen W ∧ (0 : Fin (Module.finrank ℝ E - k) → ℝ) ∈ W ∧
      x₀ ∈ φ.source ∧ φ x₀ = (0, 0) ∧
      φ.target = (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ W ∧
      IsFlatChartOn D k U φ := by
  obtain ⟨U₁, _, hx₀_U₁, _, V, _, hV_ind, _⟩ := hD x₀ hx₀
  have hkle : k ≤ Module.finrank ℝ E := by
    have hcard := (hV_ind x₀ hx₀_U₁).fintype_card_le_finrank
    simpa [Fintype.card_fin] using hcard
  have hdim : Module.finrank ℝ ((Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ)) =
      Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
      Fintype.card_fin]
    omega
  exact exists_flat_chart_of_involutive_of_finrank hdim hx₀ hD hinv

end FiniteDimensionalFrobenius

section ManifoldFrobenius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]

/-- **Projection of an Involutive Local Frame to a Commuting Local Frame (Smooth Manifold)**
(Lee, Ch. 19, Theorem 19.12):

Given a smooth rank-`k` involutive distribution `D` on an open set `U ⊆ M` of a boundaryless
smooth Banach manifold and a point `x₀ ∈ U`, there exist an open neighborhood `U' ⊆ U` of `x₀`
and a smooth local frame `W` for `D` on `U'` whose vector fields commute pairwise
(`VectorField.mlieBracket I (W i) (W j) x = 0` for all `i, j` and `x ∈ U'`). -/
theorem exists_commuting_frame_manifold_of_involutive
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M} {x₀ : M}
    (hx₀ : x₀ ∈ U)
    (hD : IsSmoothDistributionOnManifold I D k U)
    (hinv : IsInvolutiveOnManifold I D U) :
    ∃ (U' : Set M) (W : Fin k → (x : M) → TangentSpace I x),
      IsOpen U' ∧ x₀ ∈ U' ∧ U' ⊆ U ∧
      IsSmoothLocalFrameOnManifold I D k W U' ∧
      (∀ i j : Fin k, ∀ x ∈ U', VectorField.mlieBracket I (W i) (W j) x = 0) := by
  obtain ⟨U₁, hU₁_open, hx₀_U₁, hU₁_sub, V, hV_cd, hV_ind, hV_span⟩ := hD x₀ hx₀
  let c := extChartAt I x₀
  have hrange : range I = Set.univ := I.range_eq_univ
  have hc_src : x₀ ∈ c.source := mem_extChartAt_source x₀
  have hc_src_open : IsOpen c.source := isOpen_extChartAt_source x₀
  have hc_tgt_open : IsOpen c.target := by
    rw [extChartAt_target, hrange, inter_univ]
    exact (chartAt H x₀).open_target.preimage I.continuous_symm
  let B_c : Set E := c.target ∩ c.symm ⁻¹' (U₁ ∩ c.source)
  have hBc_open : IsOpen B_c :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hc_tgt_open (hU₁_open.inter hc_src_open)
  have hcx₀_Bc : c x₀ ∈ B_c :=
    ⟨mem_extChartAt_target x₀, by simpa [c.left_inv hc_src] using ⟨hx₀_U₁, hc_src⟩⟩
  let pull : ((x : M) → TangentSpace I x) → E → E :=
    fun Z u => (VectorField.mpullback 𝓘(ℝ, E) I c.symm Z u : E)
  let V_loc : Fin k → E → E := fun i => pull (V i)
  have hV_loc_cd : ∀ i : Fin k, ContDiffOn ℝ ∞ (V_loc i) B_c := fun i =>
    contDiffOn_mpullback_extChartAt_symm hU₁_open (hV_cd i)
  have hchart_inv : ∀ u ∈ B_c,
      (mfderiv 𝓘(ℝ, E) I c.symm u).IsInvertible ∧
      (mfderiv I 𝓘(ℝ, E) c (c.symm u)).IsInvertible ∧
      mfderiv I 𝓘(ℝ, E) c (c.symm u) = (mfderiv 𝓘(ℝ, E) I c.symm u).inverse :=
    fun u hu => TruthMines.Core.Geometry.CommutingFlows.extChartAt_mfderiv_inv x₀ hu.1
  have hpull_eq : ∀ (Z : (x : M) → TangentSpace I x) (u : E), u ∈ B_c →
      pull Z u = (mfderiv I 𝓘(ℝ, E) c (c.symm u) (Z (c.symm u)) : E) := by
    intro Z u hu
    show (VectorField.mpullback 𝓘(ℝ, E) I c.symm Z u : E) = _
    rw [VectorField.mpullback_apply, ← (hchart_inv u hu).2.2]
    rfl
  have hmf_inv_left : ∀ u ∈ B_c, ∀ v : TangentSpace I (c.symm u),
      mfderiv 𝓘(ℝ, E) I c.symm u (mfderiv I 𝓘(ℝ, E) c (c.symm u) v) = v := by
    intro u hu v
    obtain ⟨e, he⟩ := (hchart_inv u hu).1
    rw [(hchart_inv u hu).2.2, ← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply v
  have hmf_inv_right : ∀ u ∈ B_c, ∀ w : E,
      (mfderiv I 𝓘(ℝ, E) c (c.symm u) (mfderiv 𝓘(ℝ, E) I c.symm u w) : E) = w := by
    intro u hu w
    obtain ⟨e, he⟩ := (hchart_inv u hu).1
    rw [(hchart_inv u hu).2.2, ← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply w
  have hV_loc_ind : LinearIndependent ℝ (fun i => V_loc i (c x₀)) := by
    have hinj : Function.Injective (mfderiv I 𝓘(ℝ, E) c (c.symm (c x₀))) :=
      Function.LeftInverse.injective (hmf_inv_left (c x₀) hcx₀_Bc)
    have hfun : (fun i => V_loc i (c x₀)) =
        (fun v : TangentSpace I (c.symm (c x₀)) =>
          (mfderiv I 𝓘(ℝ, E) c (c.symm (c x₀)) v : E)) ∘ (fun i => V i (c.symm (c x₀))) := by
      ext i; exact hpull_eq (V i) (c x₀) hcx₀_Bc
    rw [hfun]
    have hind0 : LinearIndependent ℝ (fun i => V i (c.symm (c x₀))) := by
      rw [c.left_inv hc_src]; exact hV_ind x₀ hx₀_U₁
    exact hind0.map' (mfderiv I 𝓘(ℝ, E) c (c.symm (c x₀))).toLinearMap
      (LinearMap.ker_eq_bot.mpr hinj)
  have hV_loc_inv : ∀ i j : Fin k, ∀ u ∈ B_c,
      VectorField.lieBracket ℝ (V_loc i) (V_loc j) u ∈
        Submodule.span ℝ (Set.range fun r => V_loc r u) := by
    intro i j u hu
    have : IsManifold I (minSmoothness ℝ 2) M :=
      IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
    have hAi : MDifferentiableAt I I.tangent (T% (V i)) (c.symm u) :=
      ((hV_cd i).contMDiffAt (hU₁_open.mem_nhds hu.2.1)).mdifferentiableAt (by simp)
    have hAj : MDifferentiableAt I I.tangent (T% (V j)) (c.symm u) :=
      ((hV_cd j).contMDiffAt (hU₁_open.mem_nhds hu.2.1)).mdifferentiableAt (by simp)
    have hnat : pull (VectorField.mlieBracket I (V i) (V j)) u =
        VectorField.lieBracket ℝ (V_loc i) (V_loc j) u := by
      have h1 := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I) hAi hAj
        ((contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hu.1).contMDiffAt
          (by rw [hrange]; exact Filter.univ_mem))
        (by simp [minSmoothness_of_isRCLikeNormedField])
      have h2 := congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin
        (𝕜 := ℝ) (E := E) (V := VectorField.mpullback 𝓘(ℝ, E) I c.symm (V i))
        (W := VectorField.mpullback 𝓘(ℝ, E) I c.symm (V j)) (s := univ)) u
      rw [VectorField.mlieBracketWithin_univ] at h2
      have h3 := congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ)
        (V := V_loc i) (W := V_loc j)) u
      exact (congrArg id h1).trans (h2.trans h3)
    rw [← hnat]
    have hbr_M : VectorField.mlieBracket I (V i) (V j) (c.symm u) ∈ D (c.symm u) :=
      hinv U₁ hU₁_open hU₁_sub (V i) (V j) (hV_cd i) (hV_cd j)
        (fun y hy => by rw [← hV_span y hy]; exact Submodule.subset_span ⟨i, rfl⟩)
        (fun y hy => by rw [← hV_span y hy]; exact Submodule.subset_span ⟨j, rfl⟩)
        (c.symm u) hu.2.1
    rw [← hV_span (c.symm u) hu.2.1, Submodule.mem_span_range_iff_exists_fun] at hbr_M
    rcases hbr_M with ⟨a, ha⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨a, ?_⟩
    rw [hpull_eq _ u hu, ← ha, map_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [map_smul, ← hpull_eq (V r) u hu]; rfl
  -- Project `V_loc` to a commuting frame `W_loc` on an open `B' ⊆ B_c` around `c x₀`.
  obtain ⟨_, B', W_loc, hB'_open, hcx₀_B', hB'_sub, hW_loc_cd, _, hW_loc_ind, hW_loc_span,
    hW_loc_comm⟩ :=
    exists_commuting_frame_of_involutive hBc_open hcx₀_Bc hV_loc_cd hV_loc_ind hV_loc_inv
  -- Push `W_loc` back to `M` on `U' := c.source ∩ c ⁻¹' B'` via `mpullback I 𝓘(ℝ, E) c`.
  let U' : Set M := c.source ∩ c ⁻¹' B'
  have hU'_open : IsOpen U' :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage hc_src_open hB'_open
  have hx₀_U' : x₀ ∈ U' := ⟨hc_src, hcx₀_B'⟩
  have hU'_sub_U₁ : U' ⊆ U₁ := fun x hx => by
    have hcx : c x ∈ B_c := hB'_sub hx.2
    simpa [c.left_inv hx.1] using hcx.2.1
  let W_E : Fin k → (u : E) → TangentSpace 𝓘(ℝ, E) u := fun i u => W_loc i u
  let W : Fin k → (x : M) → TangentSpace I x :=
    fun i => VectorField.mpullback I 𝓘(ℝ, E) c (W_E i)
  have hW_cd : ∀ i : Fin k, ContMDiffOn I I.tangent ∞ (T% (W i)) U' := fun i =>
    contMDiffOn_mpullback_extChartAt hB'_open (fun u hu => (hB'_sub hu).1) (hW_loc_cd i)
  have hW_at_symm : ∀ (i : Fin k) (u : E), u ∈ B' →
      W i (c.symm u) = mfderiv 𝓘(ℝ, E) I c.symm u (W_loc i u) := by
    intro i u hu
    have hBc : u ∈ B_c := hB'_sub hu
    obtain ⟨e, he⟩ := (hchart_inv u hBc).1
    have hinv_c : (mfderiv I 𝓘(ℝ, E) c (c.symm u)).inverse = mfderiv 𝓘(ℝ, E) I c.symm u := by
      have hc_eq : mfderiv I 𝓘(ℝ, E) c (c.symm u) =
          (e.symm : TangentSpace I (c.symm u) →L[ℝ] TangentSpace 𝓘(ℝ, E) u) := by
        rw [(hchart_inv u hBc).2.2, ← he, ContinuousLinearMap.inverse_equiv]
      rw [← he]
      have h1 : (mfderiv I 𝓘(ℝ, E) c (c.symm u)).inverse =
          (e.symm : TangentSpace I (c.symm u) →L[ℝ] TangentSpace 𝓘(ℝ, E) u).inverse :=
        congrArg ContinuousLinearMap.inverse hc_eq
      exact h1.trans ((ContinuousLinearMap.inverse_equiv e.symm).trans
        (congrArg ContinuousLinearEquiv.toContinuousLinearMap e.symm_symm))
    show (mfderiv I 𝓘(ℝ, E) c (c.symm u)).inverse (W_E i (c (c.symm u))) =
      mfderiv 𝓘(ℝ, E) I c.symm u (W_loc i u)
    rw [hinv_c]
    exact congrArg (mfderiv 𝓘(ℝ, E) I c.symm u) (congrArg (W_loc i) (c.right_inv hBc.1))
  have hW_ind : ∀ x ∈ U', LinearIndependent ℝ (fun i => W i x) := by
    intro x hx
    suffices hu : ∀ u ∈ B', LinearIndependent ℝ (fun i => W i (c.symm u)) by
      have h := hu (c x) hx.2
      rwa [c.left_inv hx.1] at h
    intro u hu
    have hBc : u ∈ B_c := hB'_sub hu
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, E) I c.symm u) :=
      Function.LeftInverse.injective (hmf_inv_right u hBc)
    have hfun : (fun i => W i (c.symm u)) =
        (mfderiv 𝓘(ℝ, E) I c.symm u) ∘ (fun i => W_loc i u) := by
      ext i; exact hW_at_symm i u hu
    rw [hfun]
    exact (hW_loc_ind u hu).map' (mfderiv 𝓘(ℝ, E) I c.symm u).toLinearMap
      (LinearMap.ker_eq_bot.mpr hinj)
  have hW_span : ∀ x ∈ U', Submodule.span ℝ (Set.range fun i => W i x) = D x := by
    intro x hx
    suffices hu : ∀ u ∈ B', Submodule.span ℝ (Set.range fun i => W i (c.symm u)) = D (c.symm u) by
      have h := hu (c x) hx.2
      rwa [c.left_inv hx.1] at h
    intro u hu
    have hBc : u ∈ B_c := hB'_sub hu
    let L : E →L[ℝ] TangentSpace I (c.symm u) := mfderiv 𝓘(ℝ, E) I c.symm u
    have hLV : ∀ r : Fin k, L (V_loc r u) = V r (c.symm u) := fun r => by
      dsimp only [V_loc]
      rw [hpull_eq (V r) u hBc]
      exact hmf_inv_left u hBc (V r (c.symm u))
    have hLW : ∀ i : Fin k, L (W_loc i u) = W i (c.symm u) := fun i => (hW_at_symm i u hu).symm
    have hmap_span : Submodule.map L.toLinearMap
        (Submodule.span ℝ (Set.range fun i => W_loc i u)) =
        Submodule.span ℝ (Set.range fun i => W i (c.symm u)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact congrArg (Submodule.span ℝ ∘ Set.range) (funext hLW)
    have hmap_V : Submodule.map L.toLinearMap
        (Submodule.span ℝ (Set.range fun r => V_loc r u)) =
        Submodule.span ℝ (Set.range fun r => V r (c.symm u)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact congrArg (Submodule.span ℝ ∘ Set.range) (funext hLV)
    rw [← hmap_span, hW_loc_span u hu, hmap_V, hV_span (c.symm u) hBc.2.1]
  have hW_comm : ∀ i j : Fin k, ∀ x ∈ U', VectorField.mlieBracket I (W i) (W j) x = 0 := by
    intro i j x hx
    have : IsManifold I (minSmoothness ℝ 2) M :=
      IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
    have hWE_md : ∀ r : Fin k,
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% (W_E r)) (c x) := fun r =>
      ((contMDiffAt_vectorSpace_iff_contDiffAt (n := ∞) (V := W_E r)).mpr
        ((hW_loc_cd r).contDiffAt (hB'_open.mem_nhds hx.2))).mdifferentiableAt (by simp)
    have hc_cm : ContMDiffAt I 𝓘(ℝ, E) ∞ c x :=
      (contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).contMDiffAt
        ((isOpen_extChartAt_source x₀).mem_nhds hx.1 |> fun h => by rwa [extChartAt_source] at h)
    have hpb := VectorField.mpullback_mlieBracket (I := I) (I' := 𝓘(ℝ, E))
      (hWE_md i) (hWE_md j) hc_cm (by simp [minSmoothness_of_isRCLikeNormedField])
    have hbr0 : VectorField.mlieBracket 𝓘(ℝ, E) (W_E i) (W_E j) (c x) = 0 := by
      have h1 := congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin
        (𝕜 := ℝ) (E := E) (V := W_E i) (W := W_E j) (s := univ)) (c x)
      rw [VectorField.mlieBracketWithin_univ, VectorField.lieBracketWithin_univ] at h1
      change (VectorField.mlieBracket 𝓘(ℝ, E) (W_E i) (W_E j) (c x) : E) = 0
      rw [h1]
      exact hW_loc_comm i j (c x) hx.2
    show VectorField.mlieBracket I (VectorField.mpullback I 𝓘(ℝ, E) c (W_E i))
      (VectorField.mpullback I 𝓘(ℝ, E) c (W_E j)) x = 0
    rw [← hpb, VectorField.mpullback_apply, hbr0, map_zero]
  exact ⟨U', W, hU'_open, hx₀_U', hU'_sub_U₁.trans hU₁_sub, ⟨hW_cd, hW_ind, hW_span⟩, hW_comm⟩

/-- **Frobenius Local Flat-Chart Theorem (Boundaryless Smooth Banach Manifold)**
(Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 19, Theorem 19.12):

Given a smooth rank-`k` involutive distribution `D` on an open subset `U ⊆ M` of a boundaryless
smooth Banach manifold and a point `x₀ ∈ U`, there exist `ℓ : Fin k → StrongDual ℝ E` (defining
the closed complement `K = LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap ⊆ E`) and a local
`C^∞` flat coordinate chart `ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)` centered at `x₀` with
cube target `(Set.pi Set.univ fun _ => Ioo (-η) η) ×ˢ W`. -/
theorem exists_flat_chart_manifold_of_involutive
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M} {x₀ : M}
    (hx₀ : x₀ ∈ U)
    (hD : IsSmoothDistributionOnManifold I D k U)
    (hinv : IsInvolutiveOnManifold I D U) :
    ∃ (ℓ : Fin k → StrongDual ℝ E)
      (ψ : OpenPartialHomeomorph M
        ((Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap))
      (η : ℝ) (W : Set (LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap)),
      0 < η ∧ IsOpen W ∧ (0 : LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap) ∈ W ∧
      x₀ ∈ ψ.source ∧ ψ x₀ = (0, 0) ∧
      ψ.target = (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ W ∧
      IsFlatChartOnManifold I D k U ψ := by
  obtain ⟨U', W_f, hU'_open, hx₀', hU'_sub, ⟨hW_cd, hW_ind, hW_span⟩, hW_comm⟩ :=
    exists_commuting_frame_manifold_of_involutive hx₀ hD hinv
  obtain ⟨ℓ, ψ, η, W_tr, hη, hW_open, h0W, hx₀_src, hsrc_sub, hψx₀, htgt,
    hψ_cd, hψs_cd, hsymm_deriv, _⟩ :=
    TruthMines.Core.Geometry.CommutingFlows.exists_simultaneous_rectification_manifold
      hU'_open hx₀' hW_cd hW_comm (hW_ind x₀ hx₀')
  refine ⟨ℓ, ψ, η, W_tr, hη, hW_open, h0W, hx₀_src, hψx₀, htgt,
    hsrc_sub.trans hU'_sub, hψ_cd, hψs_cd, ?_⟩
  intro q hq
  have hx' : ψ.symm q ∈ U' := hsrc_sub (ψ.map_target hq)
  rw [← hW_span (ψ.symm q) hx']
  exact congrArg (Submodule.span ℝ ∘ Set.range) (funext fun i => (hsymm_deriv i q hq).symm)

/-- **The Frobenius Theorem (Boundaryless Smooth Manifold, open subset)**
(Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 19, Theorem 19.12):

A smooth rank-`k` distribution `D` on an open set `U ⊆ M` is involutive on `U` if and only if it
is completely integrable on `U`. -/
theorem frobenius_theorem_manifold_on
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    (hD : IsSmoothDistributionOnManifold I D k U) :
    IsInvolutiveOnManifold I D U ↔ IsCompletelyIntegrableOnManifold I D k U := by
  constructor
  · intro hinv x₀ hx₀
    obtain ⟨ℓ, ψ, η, W, hη, hW_open, h0W, hx₀_src, hψx₀, htgt, hflat⟩ :=
      exists_flat_chart_manifold_of_involutive hx₀ hD hinv
    exact ⟨LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap, ψ, η, W,
      hη, hW_open, h0W, hx₀_src, hψx₀, htgt, hflat⟩
  · exact IsCompletelyIntegrableOnManifold.isInvolutiveOnManifold

/-- **The Frobenius Theorem (Boundaryless Smooth Banach Manifold)**
(Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 19, Theorem 19.12):

A smooth rank-`k` distribution `D` on a boundaryless smooth Banach manifold `M` is involutive
if and only if it is completely integrable (admits flat coordinate charts around every point). -/
theorem frobenius_theorem_manifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ}
    (hD : IsSmoothDistribution I D k) :
    IsInvolutive I D ↔ IsCompletelyIntegrable I D k :=
  frobenius_theorem_manifold_on hD

end ManifoldFrobenius

end TruthMines.Core.Geometry.Frobenius
