/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TruthMines.Core.Analysis.MatrixSmoothness.Basic
import TruthMines.Core.Geometry.CommutingFlows.FlowLieDerivative
import TruthMines.Core.Geometry.CommutingFlows.SimultaneousRectification

/-!
# Smooth Distributions, Involutivity, and Flat Coordinate Charts

This module defines smooth rank-`k` distributions, smooth local frames, involutivity, flat
coordinate charts, complete integrability, and local integral manifolds on both real Banach spaces
and boundaryless smooth Banach manifolds, following J. M. Lee, *Introduction to Smooth Manifolds*
(2nd ed.), GTM 218, Springer (2013), Chapter 19.

## Main definitions

* **Banach spaces**: `IsSmoothLocalFrameOn`, `IsSmoothDistributionOn`, `IsInvolutiveOn`,
  `IsFlatChartOn`, `IsCompletelyIntegrableOn`, `IsLocalIntegralManifoldOn`, `IsIntegrableOn`.
* **Smooth manifolds**: `IsSmoothLocalFrameOnManifold`, `IsSmoothDistributionOnManifold`,
  `IsSmoothDistribution`, `IsInvolutiveOnManifold`, `IsInvolutive`, `IsFlatChartOnManifold`,
  `IsCompletelyIntegrableOnManifold`, `IsCompletelyIntegrable`, `IsLocalIntegralManifoldOnManifold`,
  `IsIntegrableOnManifold`, `IsIntegrable`.

## Main results

* `exists_smooth_coeffs_of_frame`: local smooth coefficient extraction for smooth sections of a
  smooth local frame via Hahn–Banach dual functionals and Cramer's rule.
* `isInvolutiveOn_iff_frame_lieBracket` and `isInvolutiveOnManifold_iff_frame_mlieBracket`:
  a distribution spanned by a smooth local frame `(V₁, …, V_k)` is involutive iff all pairwise
  Lie brackets `[V_i, V_j]` take values in the distribution.
* `IsFlatChartOn.mem_iff_fderiv_snd_eq_zero` and `IsFlatChartOnManifold.mem_iff_mfderiv_snd_eq_zero`:
  characterization of membership in `D x` by vanishing transverse differential in a flat chart.
* `IsCompletelyIntegrableOn.isInvolutiveOn` and `IsCompletelyIntegrable.isInvolutive`:
  the converse half of the Frobenius theorem — every completely integrable distribution is
  involutive.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TruthMines.Core.Geometry.Frobenius

set_option autoImplicit false

section LinearAndMatrixHelpers

/-- Smooth local coefficient extraction for a smooth frame near `x₀`:
given `k` smooth vector fields `V : Fin k → E → E` on an open set `U` that are linearly
independent at `x₀ ∈ U`, there exist Hahn–Banach dual functionals `ℓ` and an open neighborhood
`U' ⊆ U` of `x₀` such that the Gram matrix `A x i j = ℓ i (V j x)` is nonsingular on `U'`,
`V · x` is linearly independent on `U'`, and every smooth vector field `X` taking values in
`span {V i x}` on an open `W ⊆ U'` has smooth unique coefficients `c : Fin k → E → ℝ` on `W`. -/
theorem exists_smooth_coeffs_of_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {V : Fin k → E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hV : ∀ i : Fin k, ContDiffOn ℝ ∞ (V i) U)
    (hind : LinearIndependent ℝ (fun i => V i x₀)) :
    ∃ (ℓ : Fin k → StrongDual ℝ E) (U' : Set E),
      IsOpen U' ∧ x₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ i j : Fin k, ℓ i (V j x₀) = if i = j then 1 else 0) ∧
      (∀ x ∈ U', (Matrix.of fun i j : Fin k => ℓ i (V j x)).det ≠ 0) ∧
      (∀ x ∈ U', LinearIndependent ℝ (fun i => V i x)) ∧
      (∀ (W : Set E) (X : E → E), W ⊆ U' → ContDiffOn ℝ ∞ X W →
        (∀ x ∈ W, X x ∈ Submodule.span ℝ (Set.range fun i => V i x)) →
        ∃ c : Fin k → E → ℝ,
          (∀ j : Fin k, ContDiffOn ℝ ∞ (c j) W) ∧
          (∀ x ∈ W, X x = ∑ j : Fin k, c j x • V j x)) := by
  obtain ⟨ℓ, hℓ⟩ := CommutingFlows.exists_dual_family hind
  let A : E → Matrix (Fin k) (Fin k) ℝ := fun x => Matrix.of fun i j => ℓ i (V j x)
  have hA_cd : ∀ i j : Fin k, ContDiffOn ℝ ∞ (fun x => A x i j) U := fun i j =>
    (ℓ i).contDiff.comp_contDiffOn (hV j)
  have hdet_cd : ContDiffOn ℝ ∞ (fun x => (A x).det) U := fun x hx =>
    (Analysis.MatrixSmoothness.contDiffAt_det
      (fun r s => (hA_cd r s).contDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  have hA0 : A x₀ = 1 := by
    ext i j
    simp [A, hℓ, Matrix.one_apply]
  have hdet0 : (A x₀).det ≠ 0 := by
    rw [hA0, Matrix.det_one]
    exact one_ne_zero
  let U' : Set E := U ∩ {x : E | (A x).det ≠ 0}
  have hU'_open : IsOpen U' :=
    hdet_cd.continuousOn.isOpen_inter_preimage hU isOpen_ne
  have hx₀' : x₀ ∈ U' := ⟨hx₀, hdet0⟩
  have hU'_sub : U' ⊆ U := inter_subset_left
  have hdet_U' : ∀ x ∈ U', (A x).det ≠ 0 := fun _ hx => hx.2
  have hind_U' : ∀ x ∈ U', LinearIndependent ℝ (fun i => V i x) := by
    intro x hx
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul : (A x).mulVec g = 0 := by
      ext i
      have h0 : ℓ i (∑ j, g j • V j x) = 0 := by rw [hg, map_zero]
      rw [map_sum] at h0
      simpa [Matrix.mulVec, dotProduct, A, map_smul, smul_eq_mul, mul_comm] using h0
    have hinv := Matrix.nonsing_inv_mul (A x) (isUnit_iff_ne_zero.mpr (hdet_U' x hx))
    have hg0 : g = 0 := by
      calc g = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec g := (Matrix.one_mulVec g).symm
        _ = ((A x)⁻¹ * A x).mulVec g := by rw [hinv]
        _ = (A x)⁻¹.mulVec ((A x).mulVec g) := (Matrix.mulVec_mulVec g (A x)⁻¹ (A x)).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    intro i
    exact congrFun hg0 i
  refine ⟨ℓ, U', hU'_open, hx₀', hU'_sub, hℓ, hdet_U', hind_U', ?_⟩
  intro W X hWU' hX_cd hX_mem
  let c : Fin k → E → ℝ := fun j x => ∑ i : Fin k, (A x)⁻¹ j i * ℓ i (X x)
  have hc_cd : ∀ j : Fin k, ContDiffOn ℝ ∞ (c j) W := fun j => by
    refine ContDiffOn.sum fun i _ => ?_
    have hinv_cd : ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ j i) W := fun x hx =>
      (Analysis.MatrixSmoothness.contDiffAt_inv_entry
        (fun r s => (hA_cd r s).contDiffAt (hU.mem_nhds (hU'_sub (hWU' hx))))
        (hdet_U' x (hWU' hx)) j i).contDiffWithinAt
    exact hinv_cd.mul ((ℓ i).contDiff.comp_contDiffOn hX_cd)
  refine ⟨c, hc_cd, fun x hx => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin k → ℝ, ∑ j : Fin k, g j • V j x = X x := by
    have hmem := hX_mem x hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    exact hmem
  have hAg : (A x).mulVec g = fun i => ℓ i (X x) := by
    ext i
    rw [← hg, map_sum]
    simp [Matrix.mulVec, dotProduct, A, map_smul, smul_eq_mul, mul_comm]
  have hinv := Matrix.nonsing_inv_mul (A x) (isUnit_iff_ne_zero.mpr (hdet_U' x (hWU' hx)))
  have hcg : ∀ j : Fin k, c j x = g j := by
    have heq : (fun j => c j x) = g := by
      calc (fun j => c j x) = (A x)⁻¹.mulVec (fun i => ℓ i (X x)) := by
            ext j; simp [c, Matrix.mulVec, dotProduct]
        _ = (A x)⁻¹.mulVec ((A x).mulVec g) := by rw [hAg]
        _ = ((A x)⁻¹ * A x).mulVec g := Matrix.mulVec_mulVec g (A x)⁻¹ (A x)
        _ = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec g := by rw [hinv]
        _ = g := Matrix.one_mulVec g
    intro j
    exact congrFun heq j
  calc X x = ∑ j : Fin k, g j • V j x := hg.symm
    _ = ∑ j : Fin k, c j x • V j x := by
      refine Finset.sum_congr rfl fun j _ => by rw [hcg j]

end LinearAndMatrixHelpers

section BanachDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C^∞` local frame of rank `k` for a distribution `D : E → Submodule ℝ E` on `U ⊆ E`:
`k` smooth vector fields `V₀, …, V_{k-1}` on `U` that form a basis of `D x` at every `x ∈ U`
(Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 19). -/
def IsSmoothLocalFrameOn (D : E → Submodule ℝ E) (k : ℕ) (V : Fin k → E → E) (U : Set E) : Prop :=
  (∀ i : Fin k, ContDiffOn ℝ ∞ (V i) U) ∧
  (∀ x ∈ U, LinearIndependent ℝ (fun i => V i x)) ∧
  (∀ x ∈ U, Submodule.span ℝ (Set.range fun i => V i x) = D x)

/-- A distribution `D : E → Submodule ℝ E` is a **smooth rank-`k` distribution** on `U ⊆ E` if
every point of `U` admits an open neighborhood `W ⊆ U` carrying a smooth local frame of rank `k`
for `D` (Lee, Ch. 19). -/
def IsSmoothDistributionOn (D : E → Submodule ℝ E) (k : ℕ) (U : Set E) : Prop :=
  ∀ x ∈ U, ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
    ∃ V : Fin k → E → E, IsSmoothLocalFrameOn D k V W

/-- A distribution `D : E → Submodule ℝ E` is **involutive** on `U ⊆ E` if for every open
`W ⊆ U` and every pair of smooth local sections `X, Y` of `D` on `W`, their Lie bracket
`[X, Y]` takes values in `D` on `W` (Lee, Ch. 19). -/
def IsInvolutiveOn (D : E → Submodule ℝ E) (U : Set E) : Prop :=
  ∀ (W : Set E), IsOpen W → W ⊆ U →
    ∀ (X Y : E → E), ContDiffOn ℝ ∞ X W → ContDiffOn ℝ ∞ Y W →
      (∀ x ∈ W, X x ∈ D x) → (∀ x ∈ W, Y x ∈ D x) →
      ∀ x ∈ W, VectorField.lieBracket ℝ X Y x ∈ D x

/-- A local `C^∞` diffeomorphism `φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)` is a **flat
coordinate chart** for `D` on `U` if `φ.source ⊆ U` and at every `x ∈ φ.source`, `D x` is spanned
by the first `k` coordinate vector fields `d(φ.symm)(φ x) (Pi.single i 1, 0)` (Lee, Ch. 19). -/
def IsFlatChartOn (D : E → Submodule ℝ E) (k : ℕ) (U : Set E)
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)) : Prop :=
  φ.source ⊆ U ∧
  ContDiffOn ℝ ∞ (φ : E → (Fin k → ℝ) × K) φ.source ∧
  ContDiffOn ℝ ∞ (φ.symm : (Fin k → ℝ) × K → E) φ.target ∧
  ∀ x ∈ φ.source,
    D x = Submodule.span ℝ (Set.range fun i : Fin k =>
      fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x) (Pi.single i 1, 0))

/-- A distribution `D : E → Submodule ℝ E` is **completely integrable** of rank `k` on `U ⊆ E`
if around every `x₀ ∈ U` there exists a flat coordinate chart centered at `x₀` with cube target
`(Set.pi Set.univ fun _ => Ioo (-η) η) ×ˢ W` (Lee, Ch. 19, Thm. 19.12). -/
def IsCompletelyIntegrableOn (D : E → Submodule ℝ E) (k : ℕ) (U : Set E) : Prop :=
  ∀ x₀ ∈ U, ∃ (K : Submodule ℝ E)
    (φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)) (η : ℝ) (W : Set K),
    0 < η ∧ IsOpen W ∧ (0 : K) ∈ W ∧
    x₀ ∈ φ.source ∧ φ x₀ = (0, 0) ∧
    φ.target = (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ W ∧
    IsFlatChartOn D k U φ

/-- A parameterized **local `k`-dimensional integral manifold** of `D` in `U ⊆ E` is an injective
`C^∞` immersion `ι : Ω → U` from an open set `Ω ⊆ Fin k → ℝ` whose tangent space at every
`t ∈ Ω` equals `D (ι t)` (Lee, Ch. 19). -/
def IsLocalIntegralManifoldOn (D : E → Submodule ℝ E) (k : ℕ) (U : Set E)
    (ι : (Fin k → ℝ) → E) (Ω : Set (Fin k → ℝ)) : Prop :=
  IsOpen Ω ∧
  ContDiffOn ℝ ∞ ι Ω ∧
  Set.MapsTo ι Ω U ∧
  Set.InjOn ι Ω ∧
  (∀ t ∈ Ω, Function.Injective (fderiv ℝ ι t)) ∧
  (∀ t ∈ Ω, LinearMap.range (fderiv ℝ ι t).toLinearMap = D (ι t))

/-- A distribution `D : E → Submodule ℝ E` is **integrable** of rank `k` on `U ⊆ E` if through
every point `x₀ ∈ U` there passes a local `k`-dimensional integral manifold of `D` (Lee, Ch. 19,
Thm. 19.12). -/
def IsIntegrableOn (D : E → Submodule ℝ E) (k : ℕ) (U : Set E) : Prop :=
  ∀ x₀ ∈ U, ∃ (Ω : Set (Fin k → ℝ)) (ι : (Fin k → ℝ) → E),
    (0 : Fin k → ℝ) ∈ Ω ∧ ι 0 = x₀ ∧ IsLocalIntegralManifoldOn D k U ι Ω

end BanachDefinitions

section BanachLeibnizAndFlatCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-sum additivity of `VectorField.lieBracket` in the first argument. -/
theorem lieBracket_sum_left {ι : Type*} (s : Finset ι) (V : ι → E → E) (W : E → E) {x : E}
    (hV : ∀ i ∈ s, DifferentiableAt ℝ (V i) x) :
    VectorField.lieBracket ℝ (fun y => ∑ i ∈ s, V i y) W x =
      ∑ i ∈ s, VectorField.lieBracket ℝ (V i) W x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact congrFun (VectorField.lieBracket_zero_left (𝕜 := ℝ) (W := W)) x
  | insert a s ha ih =>
    have hVa : DifferentiableAt ℝ (V a) x := hV a (Finset.mem_insert_self a s)
    have hVs : DifferentiableAt ℝ (fun y => ∑ i ∈ s, V i y) x :=
      DifferentiableAt.fun_sum fun i hi => hV i (Finset.mem_insert_of_mem hi)
    have hsum : (fun y => ∑ i ∈ insert a s, V i y) =
        V a + (fun y => ∑ i ∈ s, V i y) := by
      ext y; simp [Finset.sum_insert ha]
    rw [hsum, VectorField.lieBracket_add_left hVa hVs, Finset.sum_insert ha,
      ih fun i hi => hV i (Finset.mem_insert_of_mem hi)]

/-- Finite-sum additivity of `VectorField.lieBracket` in the second argument. -/
theorem lieBracket_sum_right {ι : Type*} (s : Finset ι) (V : E → E) (W : ι → E → E) {x : E}
    (hW : ∀ i ∈ s, DifferentiableAt ℝ (W i) x) :
    VectorField.lieBracket ℝ V (fun y => ∑ i ∈ s, W i y) x =
      ∑ i ∈ s, VectorField.lieBracket ℝ V (W i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact congrFun (VectorField.lieBracket_zero_right (𝕜 := ℝ) (W := V)) x
  | insert a s ha ih =>
    have hWa : DifferentiableAt ℝ (W a) x := hW a (Finset.mem_insert_self a s)
    have hWs : DifferentiableAt ℝ (fun y => ∑ i ∈ s, W i y) x :=
      DifferentiableAt.fun_sum fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have hsum : (fun y => ∑ i ∈ insert a s, W i y) =
        W a + (fun y => ∑ i ∈ s, W i y) := by
      ext y; simp [Finset.sum_insert ha]
    rw [hsum, VectorField.lieBracket_add_right hWa hWs, Finset.sum_insert ha,
      ih fun i hi => hW i (Finset.mem_insert_of_mem hi)]

/-- Leibniz expansion for the Lie bracket of two smooth finite linear combinations of vector fields
in a Banach space. -/
theorem lieBracket_sum_smul {k : ℕ} {V : Fin k → E → E} {f g : Fin k → E → ℝ} {x : E}
    (hV : ∀ i : Fin k, DifferentiableAt ℝ (V i) x)
    (hf : ∀ i : Fin k, DifferentiableAt ℝ (f i) x)
    (hg : ∀ j : Fin k, DifferentiableAt ℝ (g j) x) :
    VectorField.lieBracket ℝ (fun y => ∑ i : Fin k, f i y • V i y)
      (fun y => ∑ j : Fin k, g j y • V j y) x =
      ∑ i : Fin k, ∑ j : Fin k,
        ((f i x * fderiv ℝ (g j) x (V i x)) • V j x -
         (g j x * fderiv ℝ (f i) x (V j x)) • V i x +
         (f i x * g j x) • VectorField.lieBracket ℝ (V i) (V j) x) := by
  rw [lieBracket_sum_left Finset.univ (fun i y => f i y • V i y) _
    (fun i _ => (hf i).smul (hV i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lieBracket_sum_right Finset.univ _ (fun j y => g j y • V j y)
    (fun j _ => (hg j).smul (hV j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [VectorField.lieBracket_smul_left (hf i) (hV i),
    VectorField.lieBracket_smul_right (hg j) (hV j)]
  simp only [map_smul, smul_eq_mul, smul_add, smul_smul, neg_smul]
  abel

/-- If `V` is a smooth frame on an open set `U` whose pairwise Lie brackets take values in
`span {V i x}`, then the Lie bracket of any two smooth sections of `span {V i x}` on an open
`W ⊆ U` also takes values in `span {V i x}`. -/
theorem lieBracket_mem_of_frame_involutive {k : ℕ} {V : Fin k → E → E} {U : Set E}
    (hU : IsOpen U)
    (hV : ∀ i : Fin k, ContDiffOn ℝ ∞ (V i) U)
    (hind : ∀ x ∈ U, LinearIndependent ℝ (fun i => V i x))
    (hbr : ∀ i j : Fin k, ∀ x ∈ U,
      VectorField.lieBracket ℝ (V i) (V j) x ∈ Submodule.span ℝ (Set.range fun r => V r x))
    {W : Set E} (hW : IsOpen W) (hWU : W ⊆ U)
    {X Y : E → E} (hX : ContDiffOn ℝ ∞ X W) (hY : ContDiffOn ℝ ∞ Y W)
    (hX_mem : ∀ x ∈ W, X x ∈ Submodule.span ℝ (Set.range fun r => V r x))
    (hY_mem : ∀ x ∈ W, Y x ∈ Submodule.span ℝ (Set.range fun r => V r x)) :
    ∀ x ∈ W, VectorField.lieBracket ℝ X Y x ∈ Submodule.span ℝ (Set.range fun r => V r x) := by
  intro x₀ hx₀
  obtain ⟨_, U', hU'_open, hx₀', hU'_sub, _, _, _, hcoeffs⟩ :=
    exists_smooth_coeffs_of_frame hU (hWU hx₀) hV (hind x₀ (hWU hx₀))
  let W' : Set E := W ∩ U'
  have hW'_open : IsOpen W' := hW.inter hU'_open
  have hx₀_W' : x₀ ∈ W' := ⟨hx₀, hx₀'⟩
  obtain ⟨f, hf_cd, hf_eq⟩ := hcoeffs W' X inter_subset_right (hX.mono inter_subset_left)
    fun x hx => hX_mem x hx.1
  obtain ⟨g, hg_cd, hg_eq⟩ := hcoeffs W' Y inter_subset_right (hY.mono inter_subset_left)
    fun x hx => hY_mem x hx.1
  have hX_ev : X =ᶠ[𝓝 x₀] fun y => ∑ i : Fin k, f i y • V i y :=
    Filter.eventuallyEq_of_mem (hW'_open.mem_nhds hx₀_W') hf_eq
  have hY_ev : Y =ᶠ[𝓝 x₀] fun y => ∑ j : Fin k, g j y • V j y :=
    Filter.eventuallyEq_of_mem (hW'_open.mem_nhds hx₀_W') hg_eq
  rw [hX_ev.lieBracket_vectorField_eq hY_ev]
  have hV_diff : ∀ i : Fin k, DifferentiableAt ℝ (V i) x₀ := fun i =>
    ((hV i).contDiffAt (hU.mem_nhds (hWU hx₀))).differentiableAt (by simp)
  have hf_diff : ∀ i : Fin k, DifferentiableAt ℝ (f i) x₀ := fun i =>
    ((hf_cd i).contDiffAt (hW'_open.mem_nhds hx₀_W')).differentiableAt (by simp)
  have hg_diff : ∀ j : Fin k, DifferentiableAt ℝ (g j) x₀ := fun j =>
    ((hg_cd j).contDiffAt (hW'_open.mem_nhds hx₀_W')).differentiableAt (by simp)
  rw [lieBracket_sum_smul hV_diff hf_diff hg_diff]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact Submodule.smul_mem _ _ (hbr i j x₀ (hWU hx₀))

/-- **Frame Criterion for Involutivity (Banach space)** (Lee, Ch. 19):
a distribution `D` admitting a smooth local frame `V` on an open set `U` is involutive on `U`
if and only if every pairwise Lie bracket `[V i, V j]` takes values in `D` on `U`. -/
theorem isInvolutiveOn_iff_frame_lieBracket {D : E → Submodule ℝ E} {k : ℕ}
    {V : Fin k → E → E} {U : Set E} (hU : IsOpen U) (hframe : IsSmoothLocalFrameOn D k V U) :
    IsInvolutiveOn D U ↔
      ∀ i j : Fin k, ∀ x ∈ U, VectorField.lieBracket ℝ (V i) (V j) x ∈ D x := by
  rcases hframe with ⟨hV_cd, hV_ind, hV_span⟩
  constructor
  · intro hinv i j x hx
    exact hinv U hU Subset.rfl (V i) (V j) (hV_cd i) (hV_cd j)
      (fun y hy => by rw [← hV_span y hy]; exact Submodule.subset_span ⟨i, rfl⟩)
      (fun y hy => by rw [← hV_span y hy]; exact Submodule.subset_span ⟨j, rfl⟩) x hx
  · intro hbr W hW hWU X Y hX hY hX_mem hY_mem x hx
    rw [← hV_span x (hWU hx)]
    exact lieBracket_mem_of_frame_involutive hU hV_cd hV_ind
      (fun i j y hy => by rw [hV_span y hy]; exact hbr i j y hy)
      hW hWU hX hY
      (fun y hy => by rw [hV_span y (hWU hy)]; exact hX_mem y hy)
      (fun y hy => by rw [hV_span y (hWU hy)]; exact hY_mem y hy) x hx

/-- In a flat coordinate chart `φ`, the differential `fderiv ℝ φ x` and `fderiv ℝ φ.symm (φ x)` are
mutual inverses. -/
theorem IsFlatChartOn.fderiv_symm_comp_fderiv {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOn D k U φ) {x : E} (hx : x ∈ φ.source) :
    (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x)).comp
      (fderiv ℝ (φ : E → (Fin k → ℝ) × K) x) = ContinuousLinearMap.id ℝ E := by
  rcases hflat with ⟨_, hφ_cd, hφs_cd, _⟩
  have h1 : HasFDerivAt (φ : E → (Fin k → ℝ) × K)
      (fderiv ℝ (φ : E → (Fin k → ℝ) × K) x) x :=
    (hφ_cd.contDiffAt (φ.open_source.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have h2 : HasFDerivAt (φ.symm : (Fin k → ℝ) × K → E)
      (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x)) (φ x) :=
    (hφs_cd.contDiffAt (φ.open_target.mem_nhds (φ.map_source hx))).differentiableAt
      (by simp) |>.hasFDerivAt
  have hcomp : HasFDerivAt ((φ.symm : (Fin k → ℝ) × K → E) ∘ φ)
      ((fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x)).comp
        (fderiv ℝ (φ : E → (Fin k → ℝ) × K) x)) x := h2.comp x h1
  have hid : id =ᶠ[𝓝 x] ((φ.symm : (Fin k → ℝ) × K → E) ∘ φ) :=
    Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hx) fun y hy => (φ.left_inv hy).symm
  exact (hcomp.congr_of_eventuallyEq hid).unique (hasFDerivAt_id x)

/-- In a flat coordinate chart `φ`, `fderiv ℝ φ x ∘ fderiv ℝ φ.symm (φ x) = id`. -/
theorem IsFlatChartOn.fderiv_comp_fderiv_symm {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOn D k U φ) {x : E} (hx : x ∈ φ.source) :
    (fderiv ℝ (φ : E → (Fin k → ℝ) × K) x).comp
      (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x)) =
      ContinuousLinearMap.id ℝ ((Fin k → ℝ) × K) := by
  rcases hflat with ⟨_, hφ_cd, hφs_cd, _⟩
  have hq : φ x ∈ φ.target := φ.map_source hx
  have h1 : HasFDerivAt (φ.symm : (Fin k → ℝ) × K → E)
      (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x)) (φ x) :=
    (hφs_cd.contDiffAt (φ.open_target.mem_nhds hq)).differentiableAt (by simp) |>.hasFDerivAt
  have h2 : HasFDerivAt (φ : E → (Fin k → ℝ) × K)
      (fderiv ℝ (φ : E → (Fin k → ℝ) × K) x) (φ.symm (φ x)) := by
    rw [φ.left_inv hx]
    exact (hφ_cd.contDiffAt (φ.open_source.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
  have hcomp : HasFDerivAt ((φ : E → (Fin k → ℝ) × K) ∘ φ.symm)
      ((fderiv ℝ (φ : E → (Fin k → ℝ) × K) x).comp
        (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x))) (φ x) := h2.comp (φ x) h1
  have hid : id =ᶠ[𝓝 (φ x)] ((φ : E → (Fin k → ℝ) × K) ∘ φ.symm) :=
    Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds hq) fun q hq => (φ.right_inv hq).symm
  exact (hcomp.congr_of_eventuallyEq hid).unique (hasFDerivAt_id (φ x))

/-- In a flat coordinate chart `φ`, a vector `v : E` lies in `D x` if and only if its transverse
coordinate differential `(fderiv ℝ φ x v).2` vanishes. -/
theorem IsFlatChartOn.mem_iff_fderiv_snd_eq_zero {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOn D k U φ) {x : E} (hx : x ∈ φ.source) (v : E) :
    v ∈ D x ↔ (fderiv ℝ (φ : E → (Fin k → ℝ) × K) x v).2 = 0 := by
  have hL := hflat.fderiv_symm_comp_fderiv hx
  have hR := hflat.fderiv_comp_fderiv_symm hx
  rw [hflat.2.2.2 x hx, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    have hmap : fderiv ℝ (φ : E → (Fin k → ℝ) × K) x
        (∑ i : Fin k, c i • fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x) (Pi.single i 1, 0)) =
        ∑ i : Fin k, c i • (Pi.single i (1 : ℝ), (0 : K)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      congr 1
      exact congrFun (congrArg DFunLike.coe hR) (Pi.single i 1, 0)
    rw [hmap, Prod.snd_sum]
    simp
  · intro h0
    let t : Fin k → ℝ := (fderiv ℝ (φ : E → (Fin k → ℝ) × K) x v).1
    refine ⟨t, ?_⟩
    have hsum : (∑ i : Fin k, t i • (Pi.single i (1 : ℝ), (0 : K))) =
        fderiv ℝ (φ : E → (Fin k → ℝ) × K) x v := by
      apply Prod.ext
      · ext j
        rw [Prod.fst_sum, Finset.sum_apply]
        simp [t, Pi.single_apply]
      · rw [Prod.snd_sum]
        simp [h0]
    calc ∑ i : Fin k, t i • fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x) (Pi.single i 1, 0)
        = fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x)
            (∑ i : Fin k, t i • (Pi.single i (1 : ℝ), (0 : K))) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
      _ = fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x)
            (fderiv ℝ (φ : E → (Fin k → ℝ) × K) x v) := by rw [hsum]
      _ = v := congrFun (congrArg DFunLike.coe hL) v

/-- The coordinate vector fields of a flat chart `φ` form a smooth local frame for `D` on
`φ.source`. -/
theorem IsFlatChartOn.isSmoothLocalFrameOn {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOn D k U φ) :
    IsSmoothLocalFrameOn D k
      (fun i x => fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x) (Pi.single i 1, 0))
      φ.source := by
  refine ⟨?_, ?_, fun x hx => (hflat.2.2.2 x hx).symm⟩
  · intro i
    have hderiv : ContDiffOn ℝ ∞
        (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E)) φ.target :=
      ContDiffOn.fderiv_of_isOpen hflat.2.2.1 φ.open_target (by simp)
    have hcomp : ContDiffOn ℝ ∞
        (fun x => fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x)) φ.source :=
      hderiv.comp hflat.2.1 (fun x hx => φ.map_source hx)
    exact (ContinuousLinearMap.apply ℝ E (Pi.single i (1 : ℝ), (0 : K))).contDiff.comp_contDiffOn
      hcomp
  · intro x hx
    have hR := hflat.fderiv_comp_fderiv_symm hx
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : fderiv ℝ (φ : E → (Fin k → ℝ) × K) x
        (∑ j : Fin k, c j • fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x) (Pi.single j 1, 0)) =
        0 := by rw [hc, map_zero]
    rw [map_sum] at h1
    have h2 : ∑ j : Fin k, c j • (Pi.single j (1 : ℝ), (0 : K)) = 0 := by
      calc ∑ j : Fin k, c j • (Pi.single j (1 : ℝ), (0 : K))
          = ∑ j : Fin k, c j • fderiv ℝ (φ : E → (Fin k → ℝ) × K) x
              (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x) (Pi.single j 1, 0)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            exact (congrFun (congrArg DFunLike.coe hR) (Pi.single j 1, 0)).symm
        _ = 0 := by simpa only [map_smul] using h1
    have h3 := congrFun (congrArg Prod.fst h2) i
    rw [Prod.fst_sum, Finset.sum_apply] at h3
    simpa [Pi.single_apply] using h3

/-- In a complete space `E`, the coordinate vector fields of a flat chart commute pairwise, so
`D` is involutive on `φ.source`. -/
theorem IsFlatChartOn.isInvolutiveOn [CompleteSpace E] {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOn D k U φ) :
    IsInvolutiveOn D φ.source := by
  let E_f : Fin k → E → E :=
    fun i x => fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ x) (Pi.single i 1, 0)
  rw [isInvolutiveOn_iff_frame_lieBracket φ.open_source hflat.isSmoothLocalFrameOn]
  intro i j x hx
  have hEq : ∀ r : Fin k, E_f r =ᶠ[𝓝 x]
      VectorField.pullback ℝ (φ : E → (Fin k → ℝ) × K) (fun _ => (Pi.single r 1, (0 : K))) := by
    intro r
    refine Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hx) fun y hy => ?_
    have hL := hflat.fderiv_symm_comp_fderiv hy
    have hR := hflat.fderiv_comp_fderiv_symm hy
    let e : E ≃L[ℝ] ((Fin k → ℝ) × K) :=
      ContinuousLinearEquiv.equivOfInverse
        (fderiv ℝ (φ : E → (Fin k → ℝ) × K) y)
        (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ y))
        (fun v => congrFun (congrArg DFunLike.coe hL) v)
        (fun w => congrFun (congrArg DFunLike.coe hR) w)
    have hinv : (fderiv ℝ (φ : E → (Fin k → ℝ) × K) y).inverse =
        fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (φ y) := by
      change (e : E →L[ℝ] (Fin k → ℝ) × K).inverse = (e.symm : (Fin k → ℝ) × K →L[ℝ] E)
      exact ContinuousLinearMap.inverse_equiv e
    simp [E_f, VectorField.pullback, hinv]
  have hbr : VectorField.lieBracket ℝ (E_f i) (E_f j) x = 0 := by
    rw [(hEq i).lieBracket_vectorField_eq (hEq j)]
    have hpb := VectorField.pullback_lieBracket (𝕜 := ℝ) (n := ∞)
      (by simp [minSmoothness_of_isRCLikeNormedField])
      (hflat.2.1.contDiffAt (φ.open_source.mem_nhds hx))
      (differentiableAt_const (c := (Pi.single i (1 : ℝ), (0 : K))))
      (differentiableAt_const (c := (Pi.single j (1 : ℝ), (0 : K))))
    rw [← hpb]
    have hconst : VectorField.lieBracket ℝ
        (fun _ : (Fin k → ℝ) × K => (Pi.single i (1 : ℝ), (0 : K)))
        (fun _ : (Fin k → ℝ) × K => (Pi.single j (1 : ℝ), (0 : K))) (φ x) = 0 := by
      simp [VectorField.lieBracket]
    simp [VectorField.pullback, hconst]
  rw [hbr]
  exact Submodule.zero_mem (D x)

/-- Every completely integrable distribution on `U ⊆ E` is a smooth rank-`k` distribution on `U`. -/
theorem IsCompletelyIntegrableOn.isSmoothDistributionOn {D : E → Submodule ℝ E} {k : ℕ}
    {U : Set E} (hci : IsCompletelyIntegrableOn D k U) :
    IsSmoothDistributionOn D k U := by
  intro x₀ hx₀
  obtain ⟨K, φ, η, W, _, _, _, hx₀_src, _, _, hflat⟩ := hci x₀ hx₀
  exact ⟨φ.source, φ.open_source, hx₀_src, hflat.1, _, hflat.isSmoothLocalFrameOn⟩

/-- **Converse of the Frobenius Theorem (Banach space)** (Lee, Ch. 19, Thm. 19.12):
every completely integrable distribution on `U ⊆ E` is involutive on `U`. -/
theorem IsCompletelyIntegrableOn.isInvolutiveOn [CompleteSpace E] {D : E → Submodule ℝ E} {k : ℕ}
    {U : Set E} (hci : IsCompletelyIntegrableOn D k U) :
    IsInvolutiveOn D U := by
  intro W hW hWU X Y hX hY hX_mem hY_mem x₀ hx₀
  obtain ⟨K, φ, η, W_tr, _, _, _, hx₀_src, _, _, hflat⟩ := hci x₀ (hWU hx₀)
  exact hflat.isInvolutiveOn (W ∩ φ.source) (hW.inter φ.open_source) inter_subset_right
    X Y (hX.mono inter_subset_left) (hY.mono inter_subset_left)
    (fun y hy => hX_mem y hy.1) (fun y hy => hY_mem y hy.1) x₀ ⟨hx₀, hx₀_src⟩

end BanachLeibnizAndFlatCharts

section ManifoldDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A `C^∞` local frame of rank `k` for a distribution `D : (x : M) → Submodule ℝ (TangentSpace I x)`
on `U ⊆ M` (Lee, Ch. 19). -/
def IsSmoothLocalFrameOnManifold (D : (x : M) → Submodule ℝ (TangentSpace I x)) (k : ℕ)
    (V : Fin k → (x : M) → TangentSpace I x) (U : Set M) : Prop :=
  (∀ i : Fin k, ContMDiffOn I I.tangent ∞ (T% (V i)) U) ∧
  (∀ x ∈ U, LinearIndependent ℝ (fun i => V i x)) ∧
  (∀ x ∈ U, Submodule.span ℝ (Set.range fun i => V i x) = D x)

/-- A distribution `D` on `M` is a **smooth rank-`k` distribution on `U ⊆ M`** if every `x ∈ U`
admits an open neighborhood `W ⊆ U` carrying a smooth local frame of rank `k` for `D`. -/
def IsSmoothDistributionOnManifold (D : (x : M) → Submodule ℝ (TangentSpace I x)) (k : ℕ)
    (U : Set M) : Prop :=
  ∀ x ∈ U, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
    ∃ V : Fin k → (y : M) → TangentSpace I y, IsSmoothLocalFrameOnManifold I D k V W

/-- A distribution `D` on `M` is a **smooth rank-`k` distribution** on `M` (Lee, Ch. 19). -/
def IsSmoothDistribution (D : (x : M) → Submodule ℝ (TangentSpace I x)) (k : ℕ) : Prop :=
  IsSmoothDistributionOnManifold I D k Set.univ

/-- A distribution `D` on `M` is **involutive on `U ⊆ M`** if for every open `W ⊆ U` and every
pair of smooth local sections `X, Y` of `D` on `W`, their Lie bracket `[X, Y]` takes values in `D`
on `W` (Lee, Ch. 19). -/
def IsInvolutiveOnManifold (D : (x : M) → Submodule ℝ (TangentSpace I x)) (U : Set M) : Prop :=
  ∀ (W : Set M), IsOpen W → W ⊆ U →
    ∀ (X Y : (x : M) → TangentSpace I x),
      ContMDiffOn I I.tangent ∞ (T% X) W →
      ContMDiffOn I I.tangent ∞ (T% Y) W →
      (∀ x ∈ W, X x ∈ D x) → (∀ x ∈ W, Y x ∈ D x) →
      ∀ x ∈ W, VectorField.mlieBracket I X Y x ∈ D x

/-- A distribution `D` on `M` is **involutive** on `M` (Lee, Ch. 19). -/
def IsInvolutive (D : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  IsInvolutiveOnManifold I D Set.univ

/-- A local `C^∞` coordinate chart `ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)` is a **flat
coordinate chart** for `D` on `U ⊆ M` if `ψ.source ⊆ U` and at every `x ∈ ψ.source`, `D x` is
spanned by the first `k` coordinate vector fields `d(ψ.symm)(ψ x) (Pi.single i 1, 0)`
(Lee, Ch. 19). -/
def IsFlatChartOnManifold (D : (x : M) → Submodule ℝ (TangentSpace I x)) (k : ℕ) (U : Set M)
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)) : Prop :=
  ψ.source ⊆ U ∧
  ContMDiffOn I 𝓘(ℝ, (Fin k → ℝ) × K) ∞ (ψ : M → (Fin k → ℝ) × K) ψ.source ∧
  ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × K) I ∞ (ψ.symm : (Fin k → ℝ) × K → M) ψ.target ∧
  ∀ q ∈ ψ.target,
    D (ψ.symm q) = Submodule.span ℝ (Set.range fun i : Fin k =>
      mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) q
        (Pi.single i 1, 0))

/-- A distribution `D` on `M` is **completely integrable** of rank `k` on `U ⊆ M` if around every
`x₀ ∈ U` there exists a flat coordinate chart centered at `x₀` with cube target
`(Set.pi Set.univ fun _ => Ioo (-η) η) ×ˢ W` (Lee, Ch. 19, Thm. 19.12). -/
def IsCompletelyIntegrableOnManifold (D : (x : M) → Submodule ℝ (TangentSpace I x)) (k : ℕ)
    (U : Set M) : Prop :=
  ∀ x₀ ∈ U, ∃ (K : Submodule ℝ E)
    (ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)) (η : ℝ) (W : Set K),
    0 < η ∧ IsOpen W ∧ (0 : K) ∈ W ∧
    x₀ ∈ ψ.source ∧ ψ x₀ = (0, 0) ∧
    ψ.target = (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ W ∧
    IsFlatChartOnManifold I D k U ψ

/-- A distribution `D` on `M` is **completely integrable** of rank `k` on `M` (Lee, Ch. 19,
Thm. 19.12). -/
def IsCompletelyIntegrable (D : (x : M) → Submodule ℝ (TangentSpace I x)) (k : ℕ) : Prop :=
  IsCompletelyIntegrableOnManifold I D k Set.univ

/-- A parameterized **local `k`-dimensional integral manifold** of `D` in `U ⊆ M` is an injective
`C^∞` immersion `ι : Ω → U` from an open set `Ω ⊆ Fin k → ℝ` whose tangent space at every
`t ∈ Ω` equals `D (ι t)` (Lee, Ch. 19). -/
def IsLocalIntegralManifoldOnManifold (D : (x : M) → Submodule ℝ (TangentSpace I x)) (k : ℕ)
    (U : Set M) (ι : (Fin k → ℝ) → M) (Ω : Set (Fin k → ℝ)) : Prop :=
  IsOpen Ω ∧
  ContMDiffOn 𝓘(ℝ, Fin k → ℝ) I ∞ ι Ω ∧
  Set.MapsTo ι Ω U ∧
  Set.InjOn ι Ω ∧
  (∀ t ∈ Ω, Function.Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) I ι t)) ∧
  (∀ t ∈ Ω, LinearMap.range (mfderiv 𝓘(ℝ, Fin k → ℝ) I ι t).toLinearMap = D (ι t))

/-- A distribution `D` on `M` is **integrable** of rank `k` on `U ⊆ M` if through every point
`x₀ ∈ U` there passes a local `k`-dimensional integral manifold of `D` (Lee, Ch. 19, Thm. 19.12). -/
def IsIntegrableOnManifold (D : (x : M) → Submodule ℝ (TangentSpace I x)) (k : ℕ)
    (U : Set M) : Prop :=
  ∀ x₀ ∈ U, ∃ (Ω : Set (Fin k → ℝ)) (ι : (Fin k → ℝ) → M),
    (0 : Fin k → ℝ) ∈ Ω ∧ ι 0 = x₀ ∧ IsLocalIntegralManifoldOnManifold I D k U ι Ω

/-- A distribution `D` on `M` is **integrable** of rank `k` on `M` (Lee, Ch. 19, Thm. 19.12). -/
def IsIntegrable (D : (x : M) → Submodule ℝ (TangentSpace I x)) (k : ℕ) : Prop :=
  IsIntegrableOnManifold I D k Set.univ

end ManifoldDefinitions

section ManifoldLeibnizAndFlatCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]

/-- Pullback of a smooth vector field on `U ⊆ M` along `(extChartAt I x₀).symm` is `C^∞` on the
open chart image `B_c = (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (U ∩ (extChartAt I x₀).source)`. -/
theorem contDiffOn_mpullback_extChartAt_symm {U : Set M} {x₀ : M}
    (hU : IsOpen U) {V : (x : M) → TangentSpace I x}
    (hV : ContMDiffOn I I.tangent ∞ (T% V) U) :
    ContDiffOn ℝ ∞
      (fun u : E => (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm V u : E))
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (U ∩ (extChartAt I x₀).source)) := by
  let c := extChartAt I x₀
  have hrange : range I = Set.univ := I.range_eq_univ
  have hc_tgt_open : IsOpen c.target := by
    rw [extChartAt_target, hrange, inter_univ]
    exact (chartAt H x₀).open_target.preimage I.continuous_symm
  have hUc_open : IsOpen (U ∩ c.source) := hU.inter (isOpen_extChartAt_source x₀)
  let B_c : Set E := c.target ∩ c.symm ⁻¹' (U ∩ c.source)
  have hBc_open : IsOpen B_c :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hc_tgt_open hUc_open
  have hcm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (T% (VectorField.mpullback 𝓘(ℝ, E) I c.symm V)) B_c := by
    intro u hu
    have hsymm_cd : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ c.symm (range I) u :=
      contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hu.1
    have hsymm_inv : (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) u).IsInvertible :=
      isInvertible_mfderivWithin_extChartAt_symm hu.1
    have hmaps : c.symm ⁻¹' U ∈ 𝓝[B_c] u :=
      Filter.mem_of_superset self_mem_nhdsWithin (fun v hv => hv.2.1)
    have h1 := ContMDiffWithinAt.mpullbackWithin_vectorField_of_eq'
      (hV (c.symm u) hu.2.1) hsymm_cd hsymm_inv hu
      hBc_open.uniqueMDiffOn (by simp) hmaps
      (by rw [hrange]; exact subset_univ _) rfl
    simpa only [hrange, VectorField.mpullbackWithin_univ] using h1
  have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun u : E => (VectorField.mpullback 𝓘(ℝ, E) I c.symm V u : E)) B_c :=
    (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp_contMDiffOn hcm
  exact contMDiffOn_iff_contDiffOn.mp hcomp

/-- Pushforward of a `C^∞` vector field on an open subset `B ⊆ (extChartAt I x₀).target` along
`extChartAt I x₀` (i.e. `mpullback I 𝓘(ℝ, E) (extChartAt I x₀)`) is `C^∞` on
`c.source ∩ c ⁻¹' B`. -/
theorem contMDiffOn_mpullback_extChartAt {B : Set E} {x₀ : M}
    (hB : IsOpen B) (hBt : B ⊆ (extChartAt I x₀).target) {W : E → E}
    (hW : ContDiffOn ℝ ∞ W B) :
    ContMDiffOn I I.tangent ∞
      (T% (VectorField.mpullback I 𝓘(ℝ, E) (extChartAt I x₀)
        (fun u : E => (W u : TangentSpace 𝓘(ℝ, E) u))))
      ((extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' B) := by
  let c := extChartAt I x₀
  let S : Set M := c.source ∩ c ⁻¹' B
  have hS_open : IsOpen S :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) hB
  let W' : (u : E) → TangentSpace 𝓘(ℝ, E) u := fun u => W u
  have hW_cm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% W') B :=
    (contMDiffOn_vectorSpace_iff_contDiffOn (V := W')).mpr hW
  intro x hx
  have hc_cd : ContMDiffWithinAt I 𝓘(ℝ, E) ∞ c c.source x := by
    have h := contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞) x
      (by simpa [extChartAt_source] using hx.1)
    rwa [← extChartAt_source I x₀] at h
  have hc_inv_at : (mfderiv I 𝓘(ℝ, E) c x).IsInvertible := by
    have hinv := (TruthMines.Core.Geometry.CommutingFlows.extChartAt_mfderiv_inv
      (I := I) x₀ (hBt hx.2)).2.1
    rwa [c.left_inv hx.1] at hinv
  have hc_inv : (mfderivWithin I 𝓘(ℝ, E) c c.source x).IsInvertible := by
    rw [mfderivWithin_eq_mfderiv ((isOpen_extChartAt_source x₀).uniqueMDiffWithinAt hx.1)
      (mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hx.1))]
    exact hc_inv_at
  have hmaps : c ⁻¹' B ∈ 𝓝[S] x :=
    Filter.mem_of_superset self_mem_nhdsWithin (fun y hy => hy.2)
  have h1 := ContMDiffWithinAt.mpullbackWithin_vectorField_of_eq'
    (hW_cm (c x) hx.2) hc_cd hc_inv hx hS_open.uniqueMDiffOn (by simp) hmaps
    inter_subset_left rfl
  have heq : VectorField.mpullbackWithin I 𝓘(ℝ, E) c W' c.source =ᶠ[𝓝 x]
      VectorField.mpullback I 𝓘(ℝ, E) c W' := by
    refine Filter.eventuallyEq_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hx.1) fun y hy => ?_
    have hmd : MDifferentiableAt I 𝓘(ℝ, E) c y :=
      mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hy)
    simp only [VectorField.mpullbackWithin, VectorField.mpullback]
    rw [mfderivWithin_eq_mfderiv ((isOpen_extChartAt_source x₀).uniqueMDiffWithinAt hy) hmd]
  exact h1.congr_of_eventuallyEq (nhdsWithin_le_nhds (heq.mono fun y hy => by
    show Bundle.TotalSpace.mk' E y _ = Bundle.TotalSpace.mk' E y _; rw [hy]))
    (by show Bundle.TotalSpace.mk' E x _ = Bundle.TotalSpace.mk' E x _
        rw [heq.self_of_nhds])

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] in
/-- In a flat coordinate chart `ψ` on a smooth manifold `M`, `mfderiv ψ.symm q` and
`mfderiv ψ (ψ.symm q)` are mutual inverses for `q ∈ ψ.target`. -/
theorem IsFlatChartOnManifold.mfderiv_symm_comp_mfderiv
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOnManifold I D k U ψ) {q : (Fin k → ℝ) × K} (hq : q ∈ ψ.target) :
    (mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) q).comp
      (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm q)) =
      ContinuousLinearMap.id ℝ (TangentSpace I (ψ.symm q)) := by
  have hx : ψ.symm q ∈ ψ.source := ψ.map_target hq
  have h1 : MDifferentiableAt I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm q) :=
    (hflat.2.1.contMDiffAt (ψ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) (ψ (ψ.symm q))
      (mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) q) := by
    rw [ψ.right_inv hq]
    exact ((hflat.2.2.1.contMDiffAt (ψ.open_target.mem_nhds hq)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hcomp := h2.comp (ψ.symm q) h1.hasMFDerivAt
  have hid : HasMFDerivAt I I ((ψ.symm : (Fin k → ℝ) × K → M) ∘ ψ) (ψ.symm q)
      (ContinuousLinearMap.id ℝ (TangentSpace I (ψ.symm q))) :=
    (hasMFDerivAt_id (I := I) (x := ψ.symm q)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (ψ.open_source.mem_nhds hx) fun y hy => ψ.left_inv hy)
  exact hcomp.mfderiv.symm.trans hid.mfderiv

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] in
/-- In a flat coordinate chart `ψ` on `M`, `mfderiv ψ (ψ.symm q) ∘ mfderiv ψ.symm q = id`. -/
theorem IsFlatChartOnManifold.mfderiv_comp_mfderiv_symm
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOnManifold I D k U ψ) {q : (Fin k → ℝ) × K} (hq : q ∈ ψ.target) :
    (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm q)).comp
      (mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) q) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, (Fin k → ℝ) × K) q) := by
  have hx : ψ.symm q ∈ ψ.source := ψ.map_target hq
  have h1 : MDifferentiableAt 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) q :=
    (hflat.2.2.1.contMDiffAt (ψ.open_target.mem_nhds hq)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm q) :=
    (hflat.2.1.contMDiffAt (ψ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcomp := h2.hasMFDerivAt.comp q h1.hasMFDerivAt
  have hid : HasMFDerivAt 𝓘(ℝ, (Fin k → ℝ) × K) 𝓘(ℝ, (Fin k → ℝ) × K)
      ((ψ : M → (Fin k → ℝ) × K) ∘ ψ.symm) q
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, (Fin k → ℝ) × K) q)) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, (Fin k → ℝ) × K)) (x := q)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (ψ.open_target.mem_nhds hq) fun r hr => ψ.right_inv hr)
  exact hcomp.mfderiv.symm.trans hid.mfderiv

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] in
/-- In a flat coordinate chart `ψ` on `M`, a tangent vector `v : TangentSpace I x` at `x ∈ ψ.source`
lies in `D x` if and only if its transverse differential
`(mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) ψ x v).2 = 0`. -/
theorem IsFlatChartOnManifold.mem_iff_mfderiv_snd_eq_zero
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOnManifold I D k U ψ) {x : M} (hx : x ∈ ψ.source)
    (v : TangentSpace I x) :
    v ∈ D x ↔ (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) x v).2 = 0 := by
  have hq : ψ x ∈ ψ.target := ψ.map_source hx
  have hxeq : ψ.symm (ψ x) = x := ψ.left_inv hx
  suffices hmain : ∀ (q : (Fin k → ℝ) × K), q ∈ ψ.target →
      ∀ (w : TangentSpace I (ψ.symm q)),
        w ∈ D (ψ.symm q) ↔
          (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm q) w).2 = 0 by
    have h := hmain (ψ x) hq
    rw [hxeq] at h
    exact h v
  intro q hq' w
  have hL := hflat.mfderiv_symm_comp_mfderiv hq'
  have hR := hflat.mfderiv_comp_mfderiv_symm hq'
  let dψ : TangentSpace I (ψ.symm q) →L[ℝ] ((Fin k → ℝ) × K) :=
    mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm q)
  let dψs : ((Fin k → ℝ) × K) →L[ℝ] TangentSpace I (ψ.symm q) :=
    mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) q
  have hL_app : ∀ u : TangentSpace I (ψ.symm q), dψs (dψ u) = u :=
    fun u => congrFun (congrArg DFunLike.coe hL) u
  have hR_app : ∀ p : (Fin k → ℝ) × K, dψ (dψs p) = p :=
    fun p => congrFun (congrArg DFunLike.coe hR) p
  rw [hflat.2.2.2 q hq', Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    have hmap : dψ (∑ i : Fin k, c i • dψs (Pi.single i 1, 0)) =
        ∑ i : Fin k, c i • (Pi.single i (1 : ℝ), (0 : K)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, hR_app]
    change (dψ (∑ i : Fin k, c i • dψs (Pi.single i 1, 0))).2 = 0
    rw [hmap, Prod.snd_sum]
    simp
  · intro h0
    refine ⟨(dψ w).1, ?_⟩
    have hsum : (∑ i : Fin k, (dψ w).1 i • (Pi.single i (1 : ℝ), (0 : K))) = dψ w := by
      apply Prod.ext
      · ext j
        rw [Prod.fst_sum, Finset.sum_apply]
        simp [Pi.single_apply]
      · rw [Prod.snd_sum]
        simp only [Prod.smul_snd, smul_zero, Finset.sum_const_zero]
        exact h0.symm
    calc ∑ i : Fin k, (dψ w).1 i • dψs (Pi.single i 1, 0)
        = dψs (∑ i : Fin k, (dψ w).1 i • (Pi.single i (1 : ℝ), (0 : K))) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
      _ = dψs (dψ w) := by rw [hsum]
      _ = w := hL_app w

/-- **Frame Criterion for Involutivity (Smooth Manifold)** (Lee, Ch. 19):
a distribution `D` admitting a smooth local frame `V` on an open set `U ⊆ M` is involutive on `U`
if and only if every pairwise Lie bracket `[V i, V j]` takes values in `D` on `U`. -/
theorem isInvolutiveOnManifold_iff_frame_mlieBracket
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ}
    {V : Fin k → (x : M) → TangentSpace I x} {U : Set M}
    (hU : IsOpen U) (hframe : IsSmoothLocalFrameOnManifold I D k V U) :
    IsInvolutiveOnManifold I D U ↔
      ∀ i j : Fin k, ∀ x ∈ U, VectorField.mlieBracket I (V i) (V j) x ∈ D x := by
  rcases hframe with ⟨hV_cd, hV_ind, hV_span⟩
  constructor
  · intro hinv i j x hx
    exact hinv U hU Subset.rfl (V i) (V j) (hV_cd i) (hV_cd j)
      (fun y hy => by rw [← hV_span y hy]; exact Submodule.subset_span ⟨i, rfl⟩)
      (fun y hy => by rw [← hV_span y hy]; exact Submodule.subset_span ⟨j, rfl⟩) x hx
  · intro hbr W hW hWU X Y hX hY hX_mem hY_mem x₀ hx₀
    let c := extChartAt I x₀
    have hrange : range I = Set.univ := I.range_eq_univ
    have hc_src : x₀ ∈ c.source := mem_extChartAt_source x₀
    have hc_src_open : IsOpen c.source := isOpen_extChartAt_source x₀
    have hc_tgt_open : IsOpen c.target := by
      rw [extChartAt_target, hrange, inter_univ]
      exact (chartAt H x₀).open_target.preimage I.continuous_symm
    let B_U : Set E := c.target ∩ c.symm ⁻¹' (U ∩ c.source)
    let B_W : Set E := c.target ∩ c.symm ⁻¹' (W ∩ c.source)
    have hBU_open : IsOpen B_U :=
      (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hc_tgt_open (hU.inter hc_src_open)
    have hBW_open : IsOpen B_W :=
      (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hc_tgt_open (hW.inter hc_src_open)
    have hBW_sub : B_W ⊆ B_U := fun u hu => ⟨hu.1, hWU hu.2.1, hu.2.2⟩
    have hcx₀_BW : c x₀ ∈ B_W :=
      ⟨mem_extChartAt_target x₀, by simpa [c.left_inv hc_src] using ⟨hx₀, hc_src⟩⟩
    let pull : ((x : M) → TangentSpace I x) → E → E :=
      fun Z u => (VectorField.mpullback 𝓘(ℝ, E) I c.symm Z u : E)
    let V_loc : Fin k → E → E := fun i => pull (V i)
    let X_loc : E → E := pull X
    let Y_loc : E → E := pull Y
    have hV_loc_cd : ∀ i : Fin k, ContDiffOn ℝ ∞ (V_loc i) B_U := fun i =>
      contDiffOn_mpullback_extChartAt_symm hU (hV_cd i)
    have hX_loc_cd : ContDiffOn ℝ ∞ X_loc B_W :=
      contDiffOn_mpullback_extChartAt_symm hW hX
    have hY_loc_cd : ContDiffOn ℝ ∞ Y_loc B_W :=
      contDiffOn_mpullback_extChartAt_symm hW hY
    have hchart_inv : ∀ u ∈ B_U,
        (mfderiv 𝓘(ℝ, E) I c.symm u).IsInvertible ∧
        (mfderiv I 𝓘(ℝ, E) c (c.symm u)).IsInvertible ∧
        mfderiv I 𝓘(ℝ, E) c (c.symm u) = (mfderiv 𝓘(ℝ, E) I c.symm u).inverse :=
      fun u hu => TruthMines.Core.Geometry.CommutingFlows.extChartAt_mfderiv_inv x₀ hu.1
    have hpull_eq : ∀ (Z : (x : M) → TangentSpace I x) (u : E), u ∈ B_U →
        pull Z u = (mfderiv I 𝓘(ℝ, E) c (c.symm u) (Z (c.symm u)) : E) := by
      intro Z u hu
      show (VectorField.mpullback 𝓘(ℝ, E) I c.symm Z u : E) = _
      rw [VectorField.mpullback_apply, ← (hchart_inv u hu).2.2]
      rfl
    have hmf_inv : ∀ u ∈ B_U, ∀ v : TangentSpace I (c.symm u),
        mfderiv 𝓘(ℝ, E) I c.symm u (mfderiv I 𝓘(ℝ, E) c (c.symm u) v) = v := by
      intro u hu v
      obtain ⟨e, he⟩ := (hchart_inv u hu).1
      have hinv := (hchart_inv u hu).2.2
      rw [hinv, ← he, ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply v
    have hV_loc_ind : ∀ u ∈ B_U, LinearIndependent ℝ (fun i => V_loc i u) := by
      intro u hu
      have hinj : Function.Injective (mfderiv I 𝓘(ℝ, E) c (c.symm u)) :=
        Function.LeftInverse.injective (hmf_inv u hu)
      have hfun : (fun i => V_loc i u) =
          (fun v : TangentSpace I (c.symm u) => (mfderiv I 𝓘(ℝ, E) c (c.symm u) v : E)) ∘
            (fun i => V i (c.symm u)) := by
        ext i; exact hpull_eq (V i) u hu
      rw [hfun]
      exact (hV_ind (c.symm u) hu.2.1).map' (mfderiv I 𝓘(ℝ, E) c (c.symm u)).toLinearMap
        (LinearMap.ker_eq_bot.mpr hinj)
    have hmem_loc : ∀ (Z : (x : M) → TangentSpace I x) (u : E) (hu : u ∈ B_U),
        Z (c.symm u) ∈ D (c.symm u) →
        pull Z u ∈ Submodule.span ℝ (Set.range fun r => V_loc r u) := by
      intro Z u hu hZ
      rw [← hV_span (c.symm u) hu.2.1, Submodule.mem_span_range_iff_exists_fun] at hZ
      rcases hZ with ⟨a, ha⟩
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨a, ?_⟩
      rw [hpull_eq Z u hu, ← ha, map_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [map_smul, ← hpull_eq (V r) u hu]; rfl
    have hnat_br : ∀ {A B : (x : M) → TangentSpace I x} {u : E},
        u ∈ B_U →
        MDifferentiableAt I I.tangent (T% A) (c.symm u) →
        MDifferentiableAt I I.tangent (T% B) (c.symm u) →
        pull (VectorField.mlieBracket I A B) u =
          VectorField.lieBracket ℝ (pull A) (pull B) u := by
      intro A B u hu hA hB
      have : IsManifold I (minSmoothness ℝ 2) M :=
        IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
      have h1 := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I) hA hB
        ((contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hu.1).contMDiffAt
          (by rw [hrange]; exact Filter.univ_mem))
        (by simp [minSmoothness_of_isRCLikeNormedField])
      have h2 := congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin
        (𝕜 := ℝ) (E := E) (V := VectorField.mpullback 𝓘(ℝ, E) I c.symm A)
        (W := VectorField.mpullback 𝓘(ℝ, E) I c.symm B) (s := univ)) u
      rw [VectorField.mlieBracketWithin_univ] at h2
      have h3 := congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ)
        (V := pull A) (W := pull B)) u
      exact (congrArg id h1).trans (h2.trans h3)
    have hV_loc_br : ∀ i j : Fin k, ∀ u ∈ B_U,
        VectorField.lieBracket ℝ (V_loc i) (V_loc j) u ∈
          Submodule.span ℝ (Set.range fun r => V_loc r u) := by
      intro i j u hu
      have hAi : MDifferentiableAt I I.tangent (T% (V i)) (c.symm u) :=
        ((hV_cd i).contMDiffAt (hU.mem_nhds hu.2.1)).mdifferentiableAt (by simp)
      have hAj : MDifferentiableAt I I.tangent (T% (V j)) (c.symm u) :=
        ((hV_cd j).contMDiffAt (hU.mem_nhds hu.2.1)).mdifferentiableAt (by simp)
      rw [← hnat_br hu hAi hAj]
      exact hmem_loc _ u hu (hbr i j (c.symm u) hu.2.1)
    have hXY_loc : VectorField.lieBracket ℝ X_loc Y_loc (c x₀) ∈
        Submodule.span ℝ (Set.range fun r => V_loc r (c x₀)) :=
      lieBracket_mem_of_frame_involutive hBU_open hV_loc_cd hV_loc_ind hV_loc_br
        hBW_open hBW_sub hX_loc_cd hY_loc_cd
        (fun u hu => hmem_loc X u (hBW_sub hu) (hX_mem (c.symm u) hu.2.1))
        (fun u hu => hmem_loc Y u (hBW_sub hu) (hY_mem (c.symm u) hu.2.1))
        (c x₀) hcx₀_BW
    have hXd : MDifferentiableAt I I.tangent (T% X) (c.symm (c x₀)) := by
      rw [c.left_inv hc_src]
      exact (hX.contMDiffAt (hW.mem_nhds hx₀)).mdifferentiableAt (by simp)
    have hYd : MDifferentiableAt I I.tangent (T% Y) (c.symm (c x₀)) := by
      rw [c.left_inv hc_src]
      exact (hY.contMDiffAt (hW.mem_nhds hx₀)).mdifferentiableAt (by simp)
    rw [← hnat_br (hBW_sub hcx₀_BW) hXd hYd, Submodule.mem_span_range_iff_exists_fun] at hXY_loc
    rcases hXY_loc with ⟨a, ha⟩
    let L : E →L[ℝ] TangentSpace I (c.symm (c x₀)) := mfderiv 𝓘(ℝ, E) I c.symm (c x₀)
    have hback := congrArg L ha
    rw [map_sum, hpull_eq _ (c x₀) (hBW_sub hcx₀_BW)] at hback
    have hback_rhs : L (mfderiv I 𝓘(ℝ, E) c (c.symm (c x₀))
        (VectorField.mlieBracket I X Y (c.symm (c x₀))) : E) =
        VectorField.mlieBracket I X Y (c.symm (c x₀)) :=
      hmf_inv (c x₀) (hBW_sub hcx₀_BW) _
    rw [hback_rhs] at hback
    have hback' : ∑ r : Fin k, a r • V r (c.symm (c x₀)) =
        VectorField.mlieBracket I X Y (c.symm (c x₀)) := by
      refine (Finset.sum_congr rfl fun r _ => ?_).symm.trans hback
      dsimp only [V_loc]
      rw [map_smul, hpull_eq (V r) (c x₀) (hBW_sub hcx₀_BW)]
      exact congrArg (a r • ·) (hmf_inv (c x₀) (hBW_sub hcx₀_BW) (V r (c.symm (c x₀))))
    rw [c.left_inv hc_src] at hback'
    rw [← hback', ← hV_span x₀ (hWU hx₀)]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

omit [I.Boundaryless] in
/-- The pulled-back coordinate vector fields of a flat chart `ψ` on `M` form a smooth local frame
for `D` on `ψ.source`. -/
theorem IsFlatChartOnManifold.isSmoothLocalFrameOnManifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOnManifold I D k U ψ) :
    IsSmoothLocalFrameOnManifold I D k
      (fun i => VectorField.mpullback I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K)
        (fun q : (Fin k → ℝ) × K =>
          ((Pi.single i 1, (0 : K)) : TangentSpace 𝓘(ℝ, (Fin k → ℝ) × K) q)))
      ψ.source := by
  let C_f : Fin k → (q : (Fin k → ℝ) × K) → TangentSpace 𝓘(ℝ, (Fin k → ℝ) × K) q :=
    fun i _ => (Pi.single i 1, (0 : K))
  have hpb_at_symm : ∀ (i : Fin k) (q : (Fin k → ℝ) × K), q ∈ ψ.target →
      VectorField.mpullback I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (C_f i)
          (ψ.symm q) =
        mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) q (C_f i q) := by
    intro i q hq
    have hL := hflat.mfderiv_symm_comp_mfderiv hq
    have hR := hflat.mfderiv_comp_mfderiv_symm hq
    let e : TangentSpace I (ψ.symm q) ≃L[ℝ] TangentSpace 𝓘(ℝ, (Fin k → ℝ) × K) q :=
      ContinuousLinearEquiv.equivOfInverse
        (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm q))
        (mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) q)
        (fun v => congrFun (congrArg DFunLike.coe hL) v)
        (fun w => congrFun (congrArg DFunLike.coe hR) w)
    have hinv : (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm q)).inverse =
        mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) q := by
      change (e : TangentSpace I (ψ.symm q) →L[ℝ] TangentSpace 𝓘(ℝ, (Fin k → ℝ) × K) q).inverse =
        (e.symm : TangentSpace 𝓘(ℝ, (Fin k → ℝ) × K) q →L[ℝ] TangentSpace I (ψ.symm q))
      exact ContinuousLinearMap.inverse_equiv e
    simp only [VectorField.mpullback_apply, hinv]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx
    have hq : ψ x ∈ ψ.target := ψ.map_source hx
    have hconst : ContMDiffWithinAt 𝓘(ℝ, (Fin k → ℝ) × K) 𝓘(ℝ, (Fin k → ℝ) × K).tangent ∞
        (T% (C_f i)) ψ.target (ψ x) :=
      (contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt (V := C_f i)).mpr
        contDiffWithinAt_const
    have hψ_cd : ContMDiffWithinAt I 𝓘(ℝ, (Fin k → ℝ) × K) ∞
        (ψ : M → (Fin k → ℝ) × K) ψ.source x := hflat.2.1 x hx
    have hψ_inv : (mfderivWithin I 𝓘(ℝ, (Fin k → ℝ) × K)
        (ψ : M → (Fin k → ℝ) × K) ψ.source x).IsInvertible := by
      rw [mfderivWithin_eq_mfderiv (ψ.open_source.uniqueMDiffWithinAt hx)
        ((hflat.2.1.contMDiffAt (ψ.open_source.mem_nhds hx)).mdifferentiableAt (by simp))]
      have hL := hflat.mfderiv_symm_comp_mfderiv hq
      have hR := hflat.mfderiv_comp_mfderiv_symm hq
      let e : TangentSpace I (ψ.symm (ψ x)) ≃L[ℝ] TangentSpace 𝓘(ℝ, (Fin k → ℝ) × K) (ψ x) :=
        ContinuousLinearEquiv.equivOfInverse
          (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm (ψ x)))
          (mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) (ψ x))
          (fun v => congrFun (congrArg DFunLike.coe hL) v)
          (fun w => congrFun (congrArg DFunLike.coe hR) w)
      have hinv : (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K)
          (ψ.symm (ψ x))).IsInvertible := ⟨e, rfl⟩
      rwa [ψ.left_inv hx] at hinv
    have hmaps : ψ ⁻¹' ψ.target ∈ 𝓝[ψ.source] x :=
      Filter.mem_of_superset self_mem_nhdsWithin (fun y hy => ψ.map_source hy)
    have h1 := ContMDiffWithinAt.mpullbackWithin_vectorField_of_eq'
      hconst hψ_cd hψ_inv hx ψ.open_source.uniqueMDiffOn (by simp) hmaps Subset.rfl rfl
    refine h1.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy => ?_) ?_
    · show Bundle.TotalSpace.mk' E y _ = Bundle.TotalSpace.mk' E y _
      congr 1
      simp only [VectorField.mpullbackWithin, VectorField.mpullback,
        mfderivWithin_eq_mfderiv (ψ.open_source.uniqueMDiffWithinAt hy)
          ((hflat.2.1.contMDiffAt (ψ.open_source.mem_nhds hy)).mdifferentiableAt (by simp))]
      rfl
    · show Bundle.TotalSpace.mk' E x _ = Bundle.TotalSpace.mk' E x _
      congr 1
      simp only [VectorField.mpullbackWithin, VectorField.mpullback,
        mfderivWithin_eq_mfderiv (ψ.open_source.uniqueMDiffWithinAt hx)
          ((hflat.2.1.contMDiffAt (ψ.open_source.mem_nhds hx)).mdifferentiableAt (by simp))]
      rfl
  · intro x hx
    suffices hq : ∀ q ∈ ψ.target, LinearIndependent ℝ (fun i : Fin k =>
        VectorField.mpullback I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (C_f i)
          (ψ.symm q)) by
      have h := hq (ψ x) (ψ.map_source hx)
      rwa [ψ.left_inv hx] at h
    intro q hq
    have hR := hflat.mfderiv_comp_mfderiv_symm hq
    let dψ : TangentSpace I (ψ.symm q) →L[ℝ] ((Fin k → ℝ) × K) :=
      mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm q)
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : dψ (∑ j : Fin k, c j •
        VectorField.mpullback I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (C_f j)
          (ψ.symm q)) = 0 := by rw [hc, map_zero]
    rw [map_sum] at h1
    have h2 : ∑ j : Fin k, c j • (Pi.single j (1 : ℝ), (0 : K)) = 0 := by
      calc ∑ j : Fin k, c j • (Pi.single j (1 : ℝ), (0 : K))
          = ∑ j : Fin k, c j • dψ (VectorField.mpullback I 𝓘(ℝ, (Fin k → ℝ) × K)
              (ψ : M → (Fin k → ℝ) × K) (C_f j) (ψ.symm q)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hpb_at_symm j q hq]
            congr 1
            exact (congrFun (congrArg DFunLike.coe hR) (C_f j q)).symm
        _ = 0 := by simpa only [map_smul] using h1
    have h3 := congrFun (congrArg Prod.fst h2) i
    rw [Prod.fst_sum, Finset.sum_apply] at h3
    simpa [Pi.single_apply] using h3
  · intro x hx
    suffices hq : ∀ q ∈ ψ.target, Submodule.span ℝ (Set.range fun i : Fin k =>
        VectorField.mpullback I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (C_f i)
          (ψ.symm q)) = D (ψ.symm q) by
      have h := hq (ψ x) (ψ.map_source hx)
      rwa [ψ.left_inv hx] at h
    intro q hq
    rw [hflat.2.2.2 q hq]
    congr 1
    ext v
    simp [hpb_at_symm _ q hq, C_f]

/-- In a flat chart `ψ` on a boundaryless smooth manifold `M`, the distribution `D` is involutive
on `ψ.source`. -/
theorem IsFlatChartOnManifold.isInvolutiveOnManifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOnManifold I D k U ψ) :
    IsInvolutiveOnManifold I D ψ.source := by
  let C_f : Fin k → (q : (Fin k → ℝ) × K) → TangentSpace 𝓘(ℝ, (Fin k → ℝ) × K) q :=
    fun i _ => (Pi.single i 1, (0 : K))
  rw [isInvolutiveOnManifold_iff_frame_mlieBracket ψ.open_source
    hflat.isSmoothLocalFrameOnManifold]
  intro i j x hx
  have : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  have hconst_md : ∀ r : Fin k,
      MDifferentiableAt 𝓘(ℝ, (Fin k → ℝ) × K) 𝓘(ℝ, (Fin k → ℝ) × K).tangent
        (T% (C_f r)) (ψ x) := fun r =>
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := ∞) (V := C_f r)).mpr
      contDiffAt_const).mdifferentiableAt (by simp)
  have hpb := VectorField.mpullback_mlieBracket (I := I) (I' := 𝓘(ℝ, (Fin k → ℝ) × K))
    (hconst_md i) (hconst_md j)
    (hflat.2.1.contMDiffAt (ψ.open_source.mem_nhds hx))
    (by simp [minSmoothness_of_isRCLikeNormedField])
  have hconst0 : VectorField.mlieBracket 𝓘(ℝ, (Fin k → ℝ) × K) (C_f i) (C_f j) (ψ x) = 0 := by
    have h1 := congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin
      (𝕜 := ℝ) (E := (Fin k → ℝ) × K) (V := C_f i) (W := C_f j) (s := univ)) (ψ x)
    rw [VectorField.mlieBracketWithin_univ, VectorField.lieBracketWithin_univ] at h1
    change (VectorField.mlieBracket 𝓘(ℝ, (Fin k → ℝ) × K) (C_f i) (C_f j) (ψ x) :
      (Fin k → ℝ) × K) = 0
    rw [h1]
    simp [VectorField.lieBracket]
    rfl
  have hbr : VectorField.mlieBracket I
      (VectorField.mpullback I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (C_f i))
      (VectorField.mpullback I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (C_f j)) x = 0 := by
    rw [← hpb, VectorField.mpullback_apply, hconst0, map_zero]
  rw [hbr]
  exact Submodule.zero_mem (D x)

omit [I.Boundaryless] in
/-- Every completely integrable distribution on `U ⊆ M` is a smooth rank-`k` distribution on `U`. -/
theorem IsCompletelyIntegrableOnManifold.isSmoothDistributionOnManifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    (hci : IsCompletelyIntegrableOnManifold I D k U) :
    IsSmoothDistributionOnManifold I D k U := by
  intro x₀ hx₀
  obtain ⟨K, ψ, η, W, _, _, _, hx₀_src, _, _, hflat⟩ := hci x₀ hx₀
  exact ⟨ψ.source, ψ.open_source, hx₀_src, hflat.1, _, hflat.isSmoothLocalFrameOnManifold⟩

omit [I.Boundaryless] in
/-- Every completely integrable distribution on `M` is a smooth rank-`k` distribution on `M`. -/
theorem IsCompletelyIntegrable.isSmoothDistribution
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ}
    (hci : IsCompletelyIntegrable I D k) :
    IsSmoothDistribution I D k :=
  hci.isSmoothDistributionOnManifold

/-- **Converse of the Frobenius Theorem (Smooth Manifold, open subset)** (Lee, Ch. 19, Thm. 19.12):
every completely integrable distribution on `U ⊆ M` is involutive on `U`. -/
theorem IsCompletelyIntegrableOnManifold.isInvolutiveOnManifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    (hci : IsCompletelyIntegrableOnManifold I D k U) :
    IsInvolutiveOnManifold I D U := by
  intro W hW hWU X Y hX hY hX_mem hY_mem x₀ hx₀
  obtain ⟨K, ψ, η, W_tr, _, _, _, hx₀_src, _, _, hflat⟩ := hci x₀ (hWU hx₀)
  exact hflat.isInvolutiveOnManifold (W ∩ ψ.source) (hW.inter ψ.open_source) inter_subset_right
    X Y (hX.mono inter_subset_left) (hY.mono inter_subset_left)
    (fun y hy => hX_mem y hy.1) (fun y hy => hY_mem y hy.1) x₀ ⟨hx₀, hx₀_src⟩

/-- **Converse of the Frobenius Theorem (Smooth Manifold)** (Lee, Ch. 19, Thm. 19.12):
every completely integrable distribution on `M` is involutive. -/
theorem IsCompletelyIntegrable.isInvolutive
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ}
    (hci : IsCompletelyIntegrable I D k) :
    IsInvolutive I D :=
  hci.isInvolutiveOnManifold

end ManifoldLeibnizAndFlatCharts

end TruthMines.Core.Geometry.Frobenius
