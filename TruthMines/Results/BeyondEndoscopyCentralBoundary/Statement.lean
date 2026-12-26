/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Place.Below
public import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Beyond Endoscopy Central and Spectral Hankel Euler-Product Phase Transitions

Formalizes the unramified central and cuspidal spectral damped Hankel-orbital generating series
attached to symmetric powers `Sym^k` of `GL₂` over arbitrary number fields `K`, together with
their exact phase transition at the post-solvable / icosahedral threshold `k = 5` and their
four-regime spectral natural-boundary classification across all symmetric-power degrees `k ≥ 1`.

For a symmetric-power degree `k ≥ 1`:
* `symWeightMultiplicity k d m` counts the dimension of the `SL₂`-torus weight-`m` eigenspace of
  `Sym^d(Sym^k ℂ²)`.
* `clebschGordanMultiplicity k d a` is the Weyl/Clebsch–Gordan multiplicity of `Sym^{2a}(ℂ²)` inside
  `Sym^d(Sym^k ℂ²)`.
* `hankelModeSeries k a X` is the `a`-th radial mode generating series
  `R_{k, a}(X) = ∑_{d ≥ 0} mult_{Sym^{2a}}(Sym^d(Sym^k ℂ²)) X^d`.
* `localCentralFactor k X t` and `localSpectralFactor k X t α` are the unramified damped
  Beyond Endoscopy central and spectral local Euler factors at `X = (N v)^{-s}` and `t = (N v)⁻¹`,
  weighted respectively by `1` and by the `SL₂(ℂ)` character trace
  `chebyshevTrace (2 * a) α = ∑_{i=0}^{2a} α^{2a - 2i}`.
* `centralEulerProduct K S k` and `spectralEulerProduct K S k α` are the global partial Euler
  products over all finite places `v ∉ S` of `K`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BeyondEndoscopyCentralBoundary

open Filter Topology Set NumberField
open TruthMines.Core.NumberTheory.Arith
open scoped BigOperators Classical

/-- Open right half-plane `{s ∈ ℂ | σ < Re(s)}`. -/
def rightHalfPlane (σ : ℝ) : Set ℂ :=
  {s : ℂ | σ < s.re}

/-- Dimension of the `SL₂`-torus weight-`m` subspace of `Sym^d(Sym^k ℂ²)`, given by the number of
monomial multi-indices `n : Fin (k + 1) → ℕ` of total degree `d` and torus weight
`∑_{i=0}^k n_i (2i - k) = m`. -/
def symWeightMultiplicity (k d : ℕ) (m : ℤ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin (k + 1) => Finset.range (d + 1)).filter
    fun n : Fin (k + 1) → ℕ =>
      (∑ i : Fin (k + 1), n i) = d ∧
      (∑ i : Fin (k + 1), (n i : ℤ) * (2 * (i.val : ℤ) - (k : ℤ))) = m).card

/-- Exact Clebsch–Gordan multiplicity of the irreducible `(2a + 1)`-dimensional `SL₂(ℂ)`-module
`Sym^{2a}(ℂ²)` inside `Sym^d(Sym^k ℂ²)`. -/
def clebschGordanMultiplicity (k d a : ℕ) : ℤ :=
  (symWeightMultiplicity k d (2 * (a : ℤ)) : ℤ) -
    (symWeightMultiplicity k d (2 * (a : ℤ) + 2) : ℤ)

/-- Character trace `U_m(α) = tr Sym^m(diag(α, α⁻¹)) = ∑_{i=0}^m α^{m - 2i}` of a determinant-one
`GL₂` Satake root `α ∈ ℂˣ` on `Sym^m(ℂ²)`. -/
noncomputable def chebyshevTrace (m : ℕ) (α : ℂˣ) : ℂ :=
  ∑ i ∈ Finset.range (m + 1), (α : ℂ) ^ ((m : ℤ) - 2 * (i : ℤ))

/-- The `a`-th Beyond Endoscopy radial mode series `∑_{d ≥ 0} mult(k, d, a) X^d`. -/
noncomputable def hankelModeSeries (k a : ℕ) (X : ℂ) : ℂ :=
  ∑' d : ℕ, (clebschGordanMultiplicity k d a : ℂ) * X ^ d

/-- Local unramified damped Beyond Endoscopy central generating factor
`C_k(X, t) = ∑_{a ≥ 0} R_{k, a}(X) t^a`. -/
noncomputable def localCentralFactor (k : ℕ) (X t : ℂ) : ℂ :=
  ∑' a : ℕ, hankelModeSeries k a X * t ^ a

/-- Local unramified damped Beyond Endoscopy spectral generating factor
`B_k(X, t; α) = ∑_{a ≥ 0} R_{k, a}(X) t^a U_{2a}(α)`. -/
noncomputable def localSpectralFactor (k : ℕ) (X t : ℂ) (α : ℂˣ) : ℂ :=
  ∑' a : ℕ, hankelModeSeries k a X * t ^ a * chebyshevTrace (2 * a) α

/-- Global partial Beyond Endoscopy central Euler product outside `S`:
`𝒞_k^S(K, s) = ∏'_{v ∉ S} C_k((N v)^{-s}, (N v)⁻¹)`. -/
noncomputable def centralEulerProduct (K : Type*) [Field K] [NumberField K]
    (S : Finset (FinPlace K)) (k : ℕ) (s : ℂ) : ℂ :=
  ∏' v : {v : FinPlace K // v ∉ S},
    localCentralFactor k ((v.1.asIdeal.absNorm : ℂ) ^ (-s)) ((v.1.asIdeal.absNorm : ℂ)⁻¹)

/-- Global partial Beyond Endoscopy spectral Euler product outside `S`:
`ℬ_k^S(K, s; α) = ∏'_{v ∉ S} B_k((N v)^{-s}, (N v)⁻¹; α_v)`. -/
noncomputable def spectralEulerProduct (K : Type*) [Field K] [NumberField K]
    (S : Finset (FinPlace K)) (k : ℕ) (α : FinPlace K → ℂˣ) (s : ℂ) : ℂ :=
  ∏' v : {v : FinPlace K // v ∉ S},
    localSpectralFactor k ((v.1.asIdeal.absNorm : ℂ) ^ (-s)) ((v.1.asIdeal.absNorm : ℂ)⁻¹) (α v.1)

/-- Canonical normal-form meromorphic continuation of a Dirichlet/Euler product `P` from the
convergence half-plane `{Re(s) > 1}` to the entire open right half-plane `{Re(s) > 0}`, together
with nonvanishing at `s = 2`. -/
def IsRightHalfPlaneContinuation (P F : ℂ → ℂ) : Prop :=
  MeromorphicNFOn F (rightHalfPlane 0) ∧
    (∀ s : ℂ, 1 < s.re → F s = P s) ∧
    F 2 ≠ 0

/-- A boundary point `z₀ ∈ ℂ` is a right-half-plane zero accumulation point of `F` if every disk
around `z₀` contains points `s` strictly inside `{Re(s) > 0}` at which `F` is analytic and vanishes
with strictly positive meromorphic order. -/
def HasRightHalfPlaneZeroClusterAt (F : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ s : ℂ, 0 < s.re ∧ ‖s - z₀‖ < ε ∧ AnalyticAt ℂ F s ∧ F s = 0 ∧
      0 < meromorphicOrderAt F s

/-- `F` admits a meromorphic continuation from `{Re(s) > 0}` across `z₀ ∈ ℂ` if there exist an
open neighborhood `U` of `z₀` and a meromorphic function `G` on `U` agreeing germ-wise with `F` at
every point of `U ∩ {Re(s) > 0}`. -/
def AdmitsMeromorphicContinuationAcross (F : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∃ (U : Set ℂ) (G : ℂ → ℂ),
    IsOpen U ∧ z₀ ∈ U ∧ MeromorphicOn G U ∧
      ∀ s ∈ U ∩ rightHalfPlane 0, G =ᶠ[𝓝[≠] s] F

/-- Finite set of all finite places `v` of `K` with absolute norm `N(v) ≤ N`. -/
noncomputable def placesUpTo (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    Finset (FinPlace K) :=
  ((Finset.Icc 1 N).biUnion (pPlaces K)).filter (fun v => v.asIdeal.absNorm ≤ N)

/-- Logarithmic prime-norm mean zero condition `lim_{N → ∞} (log N / N) ∑_{v ∉ S, N(v) ≤ N} f(v) = 0`. -/
def HasPrimeNormMeanZero (K : Type*) [Field K] [NumberField K]
    (S : Finset (FinPlace K)) (f : FinPlace K → ℂ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ => ((Real.log N / N : ℝ) : ℂ) * ∑ v ∈ placesUpTo K N \ S, f v)
    Filter.atTop (𝓝 0)

/-- An unramified `SL₂(ℂ)`-normalized unitary parameter family outside `S` satisfying a
sub-trivial local exponent bound `max(‖α_v‖, ‖α_v⁻¹‖) ≤ (N v)^θ` (`0 ≤ θ < 1/2`) and
Rankin–Selberg `L²`-summability `∑_{v ∉ S} max(‖α_v‖, ‖α_v⁻¹‖)² (N v)^{-σ} < ∞` for every `σ > 1`. -/
def IsSubconvexUnitaryGL2Family (K : Type*) [Field K] [NumberField K]
    (S : Finset (FinPlace K)) (α : FinPlace K → ℂˣ) : Prop :=
  (∀ v ∉ S,
    starRingEnd ℂ (α v : ℂ) = (((α v)⁻¹ : ℂˣ) : ℂ) ∨
      starRingEnd ℂ (α v : ℂ) = (α v : ℂ)) ∧
  (∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 / 2 ∧
    ∀ v ∉ S, max ‖(α v : ℂ)‖ ‖(((α v)⁻¹ : ℂˣ) : ℂ)‖ ≤ (v.asIdeal.absNorm : ℝ) ^ θ) ∧
  (∀ σ : ℝ, 1 < σ →
    Summable (fun v : {v : FinPlace K // v ∉ S} =>
      (max ‖(α v.1 : ℂ)‖ ‖(((α v.1)⁻¹ : ℂˣ) : ℂ)‖) ^ 2 *
        (v.1.asIdeal.absNorm : ℝ) ^ (-σ)))

/-! ## Headline Claims -/

/-- **All-Degree Beyond Endoscopy Central Hankel Phase-Transition Dichotomy**:
Over every number field `K`, outside every finite set `S` of finite places, and for every
symmetric-power degree `k ≥ 1`:
1. `centralEulerProduct K S k` converges absolutely and is nonvanishing on `{Re(s) > 1}`, and
   admits a unique normal-form meromorphic continuation `F` on `{Re(s) > 0}`.
2. **Exact Phase Transition at `k = 5`**:
   * In the solvable regime `1 ≤ k ≤ 4`, `F` extends to a global meromorphic function in normal
     form on all of `ℂ` (so `AdmitsMeromorphicContinuationAcross F (τ * I)` holds for all `τ ∈ ℝ`).
   * For every post-solvable degree `k ≥ 5`, zeros of `F` in `{Re(s) > 0}` accumulate at `0 ∈ iℝ`
     (`HasRightHalfPlaneZeroClusterAt F 0`), and `F` admits no meromorphic continuation across `0`
     (`¬ AdmitsMeromorphicContinuationAcross F 0`).
3. **Dense Imaginary-Axis Natural Boundary**:
   * At the cyclotomic-core threshold degrees `k = 5` and `k = 6` over every number field `K`,
     every point `i τ` (`τ ∈ ℝ`) of the imaginary axis is a right-half-plane zero accumulation
     point of `F`, blocking meromorphic continuation across any point of `iℝ`.
   * Over `K = ℚ`, every point `i τ` (`τ ∈ ℝ`) of the imaginary axis is a right-half-plane zero
     accumulation point blocking meromorphic continuation across `i τ` for **every** `k ≥ 5`. -/
def Claim.beyondEndoscopy_central_all_degree_dichotomy : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (S : Finset (FinPlace K)) (k : ℕ), 1 ≤ k →
    (∀ s : ℂ, 1 < s.re →
      HasProd
        (fun v : {v : FinPlace K // v ∉ S} =>
          localCentralFactor k ((v.1.asIdeal.absNorm : ℂ) ^ (-s)) ((v.1.asIdeal.absNorm : ℂ)⁻¹))
        (centralEulerProduct K S k s) ∧
      centralEulerProduct K S k s ≠ 0) ∧
    (∃ F : ℂ → ℂ, IsRightHalfPlaneContinuation (centralEulerProduct K S k) F) ∧
    (∀ F₁ F₂ : ℂ → ℂ,
      IsRightHalfPlaneContinuation (centralEulerProduct K S k) F₁ →
      IsRightHalfPlaneContinuation (centralEulerProduct K S k) F₂ →
      Set.EqOn F₁ F₂ (rightHalfPlane 0)) ∧
    (∀ F : ℂ → ℂ, IsRightHalfPlaneContinuation (centralEulerProduct K S k) F →
      (k ≤ 4 → ∃ G : ℂ → ℂ, MeromorphicNFOn G Set.univ ∧ Set.EqOn G F (rightHalfPlane 0)) ∧
      (5 ≤ k → HasRightHalfPlaneZeroClusterAt F 0 ∧ ¬ AdmitsMeromorphicContinuationAcross F 0) ∧
      ((k = 5 ∨ k = 6) → ∀ τ : ℝ,
        HasRightHalfPlaneZeroClusterAt F ((τ : ℂ) * Complex.I) ∧
          ¬ AdmitsMeromorphicContinuationAcross F ((τ : ℂ) * Complex.I)))) ∧
  (∀ (S : Finset (FinPlace ℚ)) (k : ℕ), 5 ≤ k →
    ∀ F : ℂ → ℂ, IsRightHalfPlaneContinuation (centralEulerProduct ℚ S k) F →
      ∀ τ : ℝ,
        HasRightHalfPlaneZeroClusterAt F ((τ : ℂ) * Complex.I) ∧
          ¬ AdmitsMeromorphicContinuationAcross F ((τ : ℂ) * Complex.I))

/-- **Four-Regime Beyond Endoscopy Spectral Natural-Boundary Classification**:
Over every number field `K` and outside every finite set `S` of finite places:
1. **Right-Half-Plane Continuation (`∀ k ≥ 1`)**: For every sub-convex unitary `GL₂` parameter
   family `α`, `spectralEulerProduct K S k α` converges absolutely and is nonvanishing on
   `{Re(s) > 1}` and admits a unique normal-form meromorphic continuation `F` on `{Re(s) > 0}`.
2. **Universal Higher-Degree Obstruction (`∀ k ≥ 7`, zero moment hypotheses)**: For every `k ≥ 7`
   and every sub-convex unitary family `α`, zeros of `F` in `{Re(s) > 0}` accumulate at `0 ∈ iℝ`
   and block meromorphic continuation across `0` over every number field `K` (and across every
   `i τ ∈ iℝ` when `K = ℚ`).
3. **Sextic Cuspidal Natural Boundary (`k = 6`, opposite-sign `Φ₃₀` + cubic moment obstruction)**:
   For every sub-convex unitary family `α` whose `Sym²`, `Sym⁴` (`U₂, U₄`), and `Sym⁶` (`U₆`)
   traces have prime-norm mean zero, every point `i τ ∈ iℝ` is a right-half-plane zero accumulation
   point blocking meromorphic continuation across `iℝ` over every number field `K`.
4. **Quintic Dichotomy (`k = 5`, positive `U₈` threshold vs. sharp Gauss–Chebyshev evasion)**:
   * Whenever `Re(U₈(α_v)) ≥ ε₀ > 0` holds at infinitely many places `v ∉ S`, every `i τ ∈ iℝ` is a
     right-half-plane zero accumulation point blocking meromorphic continuation across `iℝ`.
   * Conversely, there exists a tempered unitary family `α` (`‖α_v‖ = 1` everywhere) satisfying
     prime-norm mean zero for **all four** solvable symmetric-power traces `U₂, U₄, U₆, U₈` such
     that `localSpectralFactor 5 X ((N v)⁻¹) (α v)` is zero-free on the open unit disk `‖X‖ < 1`
     for all but finitely many `v ∉ S`, and no point `i τ ∈ iℝ` is a right-half-plane zero
     accumulation point of `F`. -/
def Claim.beyondEndoscopy_spectral_regime_classification : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (S : Finset (FinPlace K)),
    (∀ (k : ℕ), 1 ≤ k → ∀ (α : FinPlace K → ℂˣ), IsSubconvexUnitaryGL2Family K S α →
      (∀ s : ℂ, 1 < s.re →
        HasProd
          (fun v : {v : FinPlace K // v ∉ S} =>
            localSpectralFactor k ((v.1.asIdeal.absNorm : ℂ) ^ (-s))
              ((v.1.asIdeal.absNorm : ℂ)⁻¹) (α v.1))
          (spectralEulerProduct K S k α s) ∧
        spectralEulerProduct K S k α s ≠ 0) ∧
      (∃ F : ℂ → ℂ, IsRightHalfPlaneContinuation (spectralEulerProduct K S k α) F) ∧
      (∀ F₁ F₂ : ℂ → ℂ,
        IsRightHalfPlaneContinuation (spectralEulerProduct K S k α) F₁ →
        IsRightHalfPlaneContinuation (spectralEulerProduct K S k α) F₂ →
        Set.EqOn F₁ F₂ (rightHalfPlane 0))) ∧
    (∀ (k : ℕ), 7 ≤ k → ∀ (α : FinPlace K → ℂˣ), IsSubconvexUnitaryGL2Family K S α →
      ∀ F : ℂ → ℂ, IsRightHalfPlaneContinuation (spectralEulerProduct K S k α) F →
        HasRightHalfPlaneZeroClusterAt F 0 ∧ ¬ AdmitsMeromorphicContinuationAcross F 0) ∧
    (∀ (α : FinPlace K → ℂˣ), IsSubconvexUnitaryGL2Family K S α →
      HasPrimeNormMeanZero K S (fun v => chebyshevTrace 2 (α v)) →
      HasPrimeNormMeanZero K S (fun v => chebyshevTrace 4 (α v)) →
      HasPrimeNormMeanZero K S (fun v => chebyshevTrace 6 (α v)) →
      ∀ F : ℂ → ℂ, IsRightHalfPlaneContinuation (spectralEulerProduct K S 6 α) F →
        ∀ τ : ℝ,
          HasRightHalfPlaneZeroClusterAt F ((τ : ℂ) * Complex.I) ∧
            ¬ AdmitsMeromorphicContinuationAcross F ((τ : ℂ) * Complex.I)) ∧
    (∀ (α : FinPlace K → ℂˣ), IsSubconvexUnitaryGL2Family K S α →
      (∃ ε₀ : ℝ, 0 < ε₀ ∧
        {v : FinPlace K | v ∉ S ∧ ε₀ ≤ (chebyshevTrace 8 (α v)).re}.Infinite) →
      ∀ F : ℂ → ℂ, IsRightHalfPlaneContinuation (spectralEulerProduct K S 5 α) F →
        ∀ τ : ℝ,
          HasRightHalfPlaneZeroClusterAt F ((τ : ℂ) * Complex.I) ∧
            ¬ AdmitsMeromorphicContinuationAcross F ((τ : ℂ) * Complex.I)) ∧
    (∃ α : FinPlace K → ℂˣ,
      (∀ v : FinPlace K, ‖(α v : ℂ)‖ = 1) ∧
      IsSubconvexUnitaryGL2Family K S α ∧
      (∀ j ∈ ({1, 2, 3, 4} : Finset ℕ),
        HasPrimeNormMeanZero K S (fun v => chebyshevTrace (2 * j) (α v))) ∧
      (∀ᶠ v : FinPlace K in Filter.cofinite,
        v ∉ S → ∀ X : ℂ, ‖X‖ < 1 →
          localSpectralFactor 5 X ((v.asIdeal.absNorm : ℂ)⁻¹) (α v) ≠ 0) ∧
      (∀ F : ℂ → ℂ, IsRightHalfPlaneContinuation (spectralEulerProduct K S 5 α) F →
        ∀ τ : ℝ, ¬ HasRightHalfPlaneZeroClusterAt F ((τ : ℂ) * Complex.I)))) ∧
  (∀ (S : Finset (FinPlace ℚ)) (k : ℕ), 7 ≤ k →
    ∀ (α : FinPlace ℚ → ℂˣ), IsSubconvexUnitaryGL2Family ℚ S α →
      ∀ F : ℂ → ℂ, IsRightHalfPlaneContinuation (spectralEulerProduct ℚ S k α) F →
        ∀ τ : ℝ,
          HasRightHalfPlaneZeroClusterAt F ((τ : ℂ) * Complex.I) ∧
            ¬ AdmitsMeromorphicContinuationAcross F ((τ : ℂ) * Complex.I))

end TruthMines.Results.BeyondEndoscopyCentralBoundary
