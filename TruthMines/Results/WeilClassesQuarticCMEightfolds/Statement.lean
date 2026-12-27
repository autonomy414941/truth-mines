/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Periods
public import TruthMines.Core.Geometry.Hodge.ComplexTori.Atlas
public import TruthMines.Core.Geometry.Hodge.ComplexTori.DeRham
public import TruthMines.Core.Geometry.Hodge.ComplexTori.HodgeDecomposition
public import TruthMines.Core.Geometry.Hodge.ComplexTori.Poincare
public import TruthMines.Core.Geometry.Hodge.ComplexTori.TopIntegration
public import TruthMines.Core.Geometry.Hodge.CovectorWedge
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Ring

/-!
# Algebraicity of Exceptional Quartic-CM Weil Classes on Simple Non-CM Abelian Eightfolds

This module formalizes the existence of polarized, strictly simple, non-product, non-CM complex
abelian eightfolds `A = ComplexTorus L` carrying multiplication by the biquadratic quartic CM field
`K = ℚ(√5, i)` (`[K : ℚ] = 4`) of split Weil type `(2, 2; 2, 2)` whose entire degree-`4` rational
Hodge space `Hdg²(A, ℚ) = H⁴(A, ℚ) ∩ H^{2,2}(A)` — and in particular the entire `4`-dimensional
exceptional `K`-determinant Weil subspace `HW_K(A) ⊂ Hdg²(A, ℚ)` complementing the `3`-dimensional
divisor-cup Lefschetz subspace `Lef²(A) = Span_ℚ(Hdg¹(A, ℚ) ∪ Hdg¹(A, ℚ))` — is realized by
codimension-`2` algebraic cycles (holomorphic images of compact connected `6`-dimensional complex
manifolds in `A`).

## External Problem & Primary Literature Context

- **André Weil**, *Abelian varieties and the Hodge ring*, *Collected Papers*, Vol. III (1979),
  `[1977c]`, pp. 421–429: introduces abelian varieties of Weil type with multiplication by a CM
  field `K` (`dim_K H¹(A, ℚ) = 2d`, split signature `(d, d)` at every conjugate pair of `K → ℂ`)
  and constructs the `[K : ℚ]`-dimensional space `HW_K(A) ⊂ H^{2d}(A, ℚ) ∩ H^{d,d}(A)` of
  exceptional Hodge classes outside the divisor subring on generic PEL fibers.
- **Chad Schoen**, *Hodge classes on self-products of a variety with an automorphism*,
  *Compositio Math.* **65** (1988), 3–32, and *Addendum*, *Compositio Math.* **114** (1998),
  329–336: proves algebraicity of Weil classes on imaginary-quadratic (`[K : ℚ] = 2`) abelian
  fourfolds for `ℚ(√{-3})` and `ℚ(i)`.
- **Eyal Markman**, *Secant sheaves and Weil classes on abelian varieties*,
  `arXiv:2509.23403v2` (Feb 11, 2026; *SIAM J. Appl. Algebra Geom.*), §1.1 & §12 (*"What about
  Weil classes on abelian varieties of dimension ≥ 8?"*): proves the Hodge conjecture for
  `[K : ℚ] = 2` abelian fourfolds of discriminant `-1` via secant sheaves from `ℚ(i)` sixfolds and
  poses the open problem of algebraicity of Weil classes in dimension `≥ 8` and higher-degree CM
  fields.
- **Debabrata Bhattacharjee**, *Algebraic Loci of Weil Classes on Abelian Varieties*, Zenodo
  `doi:10.5281/zenodo.23227940` (`records/23221435`, v5.1.0, Oct 8, 2026): establishes via descent
  from cyclic covers of degrees `3, 4, 6` algebraicity of Weil classes across imaginary-quadratic
  (`[K : ℚ] = 2`) families while proving that secant/cyclic-descent closure *"reaches every
  imaginary quadratic family, and it reaches no CM field of higher degree"* (reaching only CM
  points for `[K : ℚ] ≥ 4`).

## Classical Bridge Between Holomorphic `6`-Manifold Pushforwards and `cl(CH²(A)_ℚ)`

For a compact complex torus `A = ComplexTorus L` equipped with an integral positive-definite
`RiemannForm L`, Riemann's and Lefschetz's embedding theorem (Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed., Theorem 4.5.1) equips `A` with the structure of a smooth projective complex
algebraic variety of dimension `8`. For any nonempty compact connected Hausdorff `6`-dimensional
complex manifold `M` and holomorphic map `f : M → A`:
1. By Remmert's Proper Mapping Theorem (*Math. Ann.* **133**, 1957) and Chow's Theorem (*Amer. J.
   Math.* **71**, 1949), the image `Z = f(M) ⊆ A` is an irreducible projective algebraic
   subvariety of `A` of complex dimension `d ≤ 6`. If `d < 6`, `df` has complex rank `< 6` (real
   rank `≤ 10 < 12`) on a dense open subset of `M`, so `f^* β = 0` for every smooth `12`-form `β`
   on `A`; if `d = 6`, `Z` has codimension `2` in `A` and `∫_M f^* β = deg(f : M → Z) · ∫_Z β`
   (Griffiths–Harris, *Principles of Algebraic Geometry*, Ch. 0, §§1–2).
2. Conversely, by Hironaka's Resolution of Singularities (*Ann. of Math.* **79**, 1964), every
   irreducible codimension-`2` algebraic subvariety `Z ⊂ A` admits a holomorphic desingularization
   `f : M → Z ↪ A` from a compact connected `6`-dimensional complex manifold `M` with
   `∫_M f^* β = ∫_Z β`.
Hence `IsAlgebraicSixfoldCycleClass L γ` holds if and only if `γ` lies in the algebraic cycle-class
image `cl(CH²(A)_ℚ) ⊆ H⁴_dR(A, ℂ)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.WeilClassesQuarticCMEightfolds

open Complex Set MeasureTheory
open scoped BigOperators ContDiff Manifold Topology
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusIntegration

/-- The `8`-dimensional complex universal covering vector space `ℂ⁸` of an abelian eightfold. -/
abbrev EightfoldCover : Type := Fin 8 → ℂ

/-! ## 1. Rational Endomorphism Algebra `End⁰(A)` and Split `ℚ(√5, i)` Weil-Type PEL Data -/

/-- The `ℚ`-vector space `End⁰(ComplexTorus L) = End(ComplexTorus L) ⊗_ℤ ℚ` of rational
holomorphic endomorphisms of `ComplexTorus L`, realized on the universal cover `ℂ⁸` via
`TruthMines.Core.Geometry.Hodge.torus_analytic_affine` as `ℂ`-linear endomorphisms `T : ℂ⁸ →ₗ[ℂ] ℂ⁸`
carrying `L` into `(1 / N) L` for some positive integer `N`. -/
def rationalEndomorphismSubspace (L : Submodule ℤ EightfoldCover) :
    Submodule ℚ (RestrictScalars ℚ ℂ (EightfoldCover →ₗ[ℂ] EightfoldCover)) where
  carrier :=
    { T | ∃ N : ℕ, 0 < N ∧
        ∀ w ∈ L, ((N : ℂ) • (RestrictScalars.addEquiv ℚ ℂ _ T w)) ∈ L }
  zero_mem' := ⟨1, Nat.one_pos, fun _ _ => by simp⟩
  add_mem' := by
    rintro T₁ T₂ ⟨N₁, hN₁, h₁⟩ ⟨N₂, hN₂, h₂⟩
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, fun w hw => ?_⟩
    have heq :
        (((N₁ * N₂ : ℕ) : ℂ) •
          (RestrictScalars.addEquiv ℚ ℂ _ (T₁ + T₂) w)) =
        (N₂ : ℤ) • ((N₁ : ℂ) • (RestrictScalars.addEquiv ℚ ℂ _ T₁ w)) +
          (N₁ : ℤ) • ((N₂ : ℂ) • (RestrictScalars.addEquiv ℚ ℂ _ T₂ w)) := by
      ext i
      simp only [map_add, LinearMap.add_apply, Pi.add_apply, Pi.smul_apply]
      simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_natCast, Nat.cast_mul]
      ring
    rw [heq]
    exact L.add_mem (L.smul_mem (N₂ : ℤ) (h₁ w hw)) (L.smul_mem (N₁ : ℤ) (h₂ w hw))
  smul_mem' := by
    rintro q T ⟨N, hN, hT⟩
    refine ⟨q.den * N, Nat.mul_pos q.pos hN, fun w hw => ?_⟩
    have hq : ((q.den : ℂ) * (q : ℂ)) = (q.num : ℂ) := by
      exact_mod_cast Rat.den_mul_eq_num q
    have heq :
        (((q.den * N : ℕ) : ℂ) •
          (RestrictScalars.addEquiv ℚ ℂ _ (q • T) w)) =
        q.num • ((N : ℂ) • (RestrictScalars.addEquiv ℚ ℂ _ T w)) := by
      change (((q.den * N : ℕ) : ℂ) •
        (((q : ℂ) • RestrictScalars.addEquiv ℚ ℂ _ T) w)) = _
      ext i
      simp only [LinearMap.smul_apply, Pi.smul_apply, Nat.cast_mul, zsmul_eq_mul, smul_eq_mul]
      calc ((q.den : ℂ) * (N : ℂ)) * ((q : ℂ) * (RestrictScalars.addEquiv ℚ ℂ _ T w i))
          = ((q.den : ℂ) * (q : ℂ)) * ((N : ℂ) * (RestrictScalars.addEquiv ℚ ℂ _ T w i)) := by
            ring
        _ = (q.num : ℂ) * ((N : ℂ) * (RestrictScalars.addEquiv ℚ ℂ _ T w i)) := by
            rw [hq]
    rw [heq]
    exact L.smul_mem q.num (hT w hw)

/-- Joint `(±√5, ±i)` complex eigenspace of `(S₅, J₄)` on the holomorphic tangent space
`T₀^{1,0} A = ℂ⁸`. -/
def weilJointEigenspace (S₅ J₄ : EightfoldCover →ₗ[ℂ] EightfoldCover) (ε δ : Bool) :
    Submodule ℂ EightfoldCover where
  carrier :=
    { v | S₅ v = (((if ε then (1 : ℝ) else -1) * Real.sqrt 5 : ℝ) : ℂ) • v ∧
          J₄ v = ((if δ then (1 : ℂ) else -1) * Complex.I) • v }
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩
    exact ⟨by rw [map_add, hu₁, hv₁, smul_add], by rw [map_add, hu₂, hv₂, smul_add]⟩
  smul_mem' := by
    rintro c v ⟨hv₁, hv₂⟩
    exact ⟨by rw [map_smul, hv₁, smul_comm], by rw [map_smul, hv₂, smul_comm]⟩

/-- Polarized split Weil-type PEL structure for the biquadratic CM field `K = ℚ(√5, i)` on an
`8`-dimensional complex torus `(ComplexTorus L, R)`:
- `S₅, J₄ ∈ End⁰(ComplexTorus L)` commute and satisfy `S₅² = 5` and `J₄² = -1`;
- the Rosati involution of `R` fixes the totally real generator `S₅` (`√5`) and negates the
  imaginary generator `J₄` (`i`), matching CM conjugation on `K / ℚ(√5)`;
- all four joint `(±√5, ±i)` eigenspaces on `T₀^{1,0} A = ℂ⁸` have equal complex dimension `2`
  (André Weil's split `(2, 2; 2, 2)` condition). -/
def IsSplitQuarticCMPELData (L : Submodule ℤ EightfoldCover) (R : RiemannForm L)
    (S₅ J₄ : EightfoldCover →ₗ[ℂ] EightfoldCover) : Prop :=
  (RestrictScalars.addEquiv ℚ ℂ _).symm S₅ ∈ rationalEndomorphismSubspace L ∧
  (RestrictScalars.addEquiv ℚ ℂ _).symm J₄ ∈ rationalEndomorphismSubspace L ∧
  S₅.comp J₄ = J₄.comp S₅ ∧
  S₅.comp S₅ = (5 : ℂ) • LinearMap.id ∧
  J₄.comp J₄ = (-1 : ℂ) • LinearMap.id ∧
  (∀ u v : EightfoldCover, R.bilin (S₅ u) v = R.bilin u (S₅ v)) ∧
  (∀ u v : EightfoldCover, R.bilin (J₄ u) v = -R.bilin u (J₄ v)) ∧
  (∀ ε δ : Bool, Module.finrank ℂ (weilJointEigenspace S₅ J₄ ε δ) = 2)

/-! ## 2. Rational Betti Subspace, Rational Hodge `(p, p)` Classes, and the `4`D Weil Space -/

/-- Degree-`k` torus smooth de Rham cohomology viewed as a `ℚ`-vector space. -/
abbrev RationalDeRhamSpace (L : Submodule ℤ EightfoldCover) [DiscreteTopology L] (k : ℕ) : Type :=
  RestrictScalars ℚ ℂ (TorusDeRhamCohomology L k)

/-- Rational Betti subspace `H^k(ComplexTorus L, ℚ) ⊂ H^k_dR(ComplexTorus L, ℂ)` consisting of
smooth de Rham classes whose unique translation-invariant representative takes rational values on
`L^k`. -/
def torusRationalClasses (L : Submodule ℤ EightfoldCover)
    [DiscreteTopology L] [IsZLattice ℝ L] (k : ℕ) :
    Submodule ℚ (RationalDeRhamSpace L k) where
  carrier :=
    { γ | ∀ w : Fin k → L,
        ∃ q : ℚ,
          ((torusDeRhamEquiv L k).symm (RestrictScalars.addEquiv ℚ ℂ _ γ))
            (fun i => (w i).val) = (q : ℂ) }
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro γ₁ γ₂ h₁ h₂ w
    obtain ⟨q₁, hq₁⟩ := h₁ w
    obtain ⟨q₂, hq₂⟩ := h₂ w
    refine ⟨q₁ + q₂, ?_⟩
    simp only [map_add, ContinuousAlternatingMap.add_apply, hq₁, hq₂, Rat.cast_add]
  smul_mem' := by
    intro r γ h w
    obtain ⟨q, hq⟩ := h w
    refine ⟨r * q, ?_⟩
    have hsmul :
        RestrictScalars.addEquiv ℚ ℂ _ (r • γ) =
          (r : ℂ) • RestrictScalars.addEquiv ℚ ℂ _ γ := rfl
    rw [hsmul, map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hq, Rat.cast_mul]

/-- Rational Hodge `(p, p)` subspace
`Hdg^p(ComplexTorus L, ℚ) = H^{2p}(ComplexTorus L, ℚ) ∩ H^{p,p}(ComplexTorus L)`. -/
def torusRationalHodgeClasses (L : Submodule ℤ EightfoldCover)
    [DiscreteTopology L] [IsZLattice ℝ L] (p : ℕ) :
    Submodule ℚ (RationalDeRhamSpace L (2 * p)) where
  carrier :=
    { γ | γ ∈ torusRationalClasses L (2 * p) ∧
          RestrictScalars.addEquiv ℚ ℂ _ γ ∈ torusPureClasses (k := 2 * p) L p }
  zero_mem' := ⟨(torusRationalClasses L (2 * p)).zero_mem, (torusPureClasses L p).zero_mem⟩
  add_mem' := fun {_ _} h₁ h₂ =>
    ⟨(torusRationalClasses L (2 * p)).add_mem h₁.1 h₂.1,
     (torusPureClasses L p).add_mem h₁.2 h₂.2⟩
  smul_mem' := fun r {_} h =>
    ⟨(torusRationalClasses L (2 * p)).smul_mem r h.1,
     (torusPureClasses L p).smul_mem (r : ℂ) h.2⟩

/-- Exterior cup product on `TorusDeRhamCohomology L` matching `SmoothForm.wedge` on translation-
invariant representatives. -/
def torusCup (L : Submodule ℤ EightfoldCover) [DiscreteTopology L] [IsZLattice ℝ L]
    (k l : ℕ) (γ₁ : TorusDeRhamCohomology L k) (γ₂ : TorusDeRhamCohomology L l) :
    TorusDeRhamCohomology L (k + l) :=
  torusDeRhamEquiv L (k + l)
    (TorusHodgeRiemann.wedgeCovector
      ((torusDeRhamEquiv L k).symm γ₁)
      ((torusDeRhamEquiv L l).symm γ₂))

/-- Divisor-cup Lefschetz subspace
`Lef²(A) = Span_ℚ { δ₁ ∪ δ₂ | δ₁, δ₂ ∈ Hdg¹(A, ℚ) } ⊆ Hdg²(A, ℚ)`. -/
def divisorCupSubspace (L : Submodule ℤ EightfoldCover)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    Submodule ℚ (RationalDeRhamSpace L 4) :=
  Submodule.span ℚ
    { γ : RationalDeRhamSpace L 4 |
      ∃ δ₁ δ₂ : RationalDeRhamSpace L 2,
        δ₁ ∈ torusRationalHodgeClasses L 1 ∧
        δ₂ ∈ torusRationalHodgeClasses L 1 ∧
        RestrictScalars.addEquiv ℚ ℂ _ γ =
          torusCup L 2 2
            (RestrictScalars.addEquiv ℚ ℂ _ δ₁)
            (RestrictScalars.addEquiv ℚ ℂ _ δ₂) }

/-- André Weil's `4`-dimensional quartic-CM determinant subspace `HW_K(A) ⊂ H⁴(A, ℚ)`, canonically
identified via `η ↦ Tr_{K/ℚ} ∘ η` with `Hom_K(⋀⁴_K H₁(A, ℚ), K)`, i.e., rational alternating
`4`-forms on `H₁(A, ℚ) = L ⊗_ℤ ℚ` that are `K`-balanced across slots under `S₅` (`√5`) and
`J₄` (`i`). -/
def weilSubspace (L : Submodule ℤ EightfoldCover) [DiscreteTopology L] [IsZLattice ℝ L]
    (S₅ J₄ : EightfoldCover →ₗ[ℂ] EightfoldCover) :
    Submodule ℚ (RationalDeRhamSpace L 4) where
  carrier :=
    { γ | γ ∈ torusRationalClasses L 4 ∧
          ∀ v : Fin 4 → EightfoldCover,
            ((torusDeRhamEquiv L 4).symm (RestrictScalars.addEquiv ℚ ℂ _ γ))
              (Function.update v 0 (S₅ (v 0))) =
            ((torusDeRhamEquiv L 4).symm (RestrictScalars.addEquiv ℚ ℂ _ γ))
              (Function.update v 1 (S₅ (v 1))) ∧
            ((torusDeRhamEquiv L 4).symm (RestrictScalars.addEquiv ℚ ℂ _ γ))
              (Function.update v 0 (J₄ (v 0))) =
            ((torusDeRhamEquiv L 4).symm (RestrictScalars.addEquiv ℚ ℂ _ γ))
              (Function.update v 1 (J₄ (v 1))) }
  zero_mem' := ⟨(torusRationalClasses L 4).zero_mem, fun _ => by simp⟩
  add_mem' := by
    intro γ₁ γ₂ h₁ h₂
    refine ⟨(torusRationalClasses L 4).add_mem h₁.1 h₂.1, fun v => ?_⟩
    obtain ⟨hs₁, hj₁⟩ := h₁.2 v
    obtain ⟨hs₂, hj₂⟩ := h₂.2 v
    simp only [map_add, ContinuousAlternatingMap.add_apply, hs₁, hs₂, hj₁, hj₂, and_self]
  smul_mem' := by
    intro r γ h
    refine ⟨(torusRationalClasses L 4).smul_mem r h.1, fun v => ?_⟩
    obtain ⟨hs, hj⟩ := h.2 v
    have hsmul :
        RestrictScalars.addEquiv ℚ ℂ _ (r • γ) =
          (r : ℂ) • RestrictScalars.addEquiv ℚ ℂ _ γ := rfl
    rw [hsmul]
    simp only [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hs, hj, and_self]

/-! ## 3. Fundamental-Class Integration on Compact Complex `6`-Manifolds & Cycle Realization -/

/-- Finite smooth partition of unity on a `d`-dimensional complex manifold `M` subordinate to
biholomorphic charts from `atlas (Fin d → ℂ) M`. Because transition maps between complex charts are
holomorphic (`det_ℝ Dτ = |det_ℂ D_ℂ τ|² > 0`), every complex chart carries the canonical complex
orientation `TorusLefschetzFrame.realFrame (Pi.basisFun ℂ (Fin d))`. -/
structure ComplexChartPartitionOfUnity (d : ℕ) (M : Type)
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] where
  ι : Type
  fintype_ι : Fintype ι
  chart : ι → OpenPartialHomeomorph M (Fin d → ℂ)
  chart_mem : ∀ j : ι, chart j ∈ atlas (Fin d → ℂ) M
  weight : ι → M → ℝ
  smooth_weight : ∀ j : ι, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ (weight j)
  nonneg_weight : ∀ (j : ι) (x : M), 0 ≤ weight j x
  tsupport_sub : ∀ j : ι, tsupport (weight j) ⊆ (chart j).source
  sum_eq_one : ∀ x : M, @Finset.sum ι ℝ _ (@Finset.univ ι fintype_ι) (fun j => weight j x) = 1

/-- Fundamental-class pullback integral `∫_M f^* a ∈ ℂ` of a smooth `12`-form `a` on
`ComplexTorus L` along a holomorphic map `f : M → ComplexTorus L` from a compact `6`-dimensional
complex manifold `M`, evaluated in complex charts with respect to the canonical complex-oriented
frame `realFrame (Pi.basisFun ℂ (Fin 6))`. -/
def sixfoldPullbackIntegral (L : Submodule ℤ EightfoldCover) [DiscreteTopology L]
    (M : Type) [TopologicalSpace M] [ChartedSpace (Fin 6 → ℂ) M]
    (f : M → ComplexTorus L) (P : ComplexChartPartitionOfUnity 6 M)
    (a : TorusSmoothForm L 12) : ℂ :=
  letI : ChartedSpace EightfoldCover (ComplexTorus L) := torusChartedSpace L
  letI : Fintype P.ι := P.fintype_ι
  letI : MeasurableSpace (Fin 6 → ℂ) := borel (Fin 6 → ℂ)
  letI : BorelSpace (Fin 6 → ℂ) := ⟨rfl⟩
  let R₆ : Module.Basis (Fin (6 * 2)) ℝ (Fin 6 → ℂ) :=
    TorusLefschetzFrame.realFrame (Pi.basisFun ℂ (Fin 6))
  let μ₆ : Measure (Fin 6 → ℂ) := R₆.addHaar
  ∑ j : P.ι,
    ∫ z in (P.chart j).target,
      ((P.weight j ((P.chart j).symm z) : ℝ) : ℂ) *
        (a.coeff (f ((P.chart j).symm z)))
          (fun k : Fin (6 * 2) =>
            mfderiv 𝓘(ℝ, Fin 6 → ℂ) 𝓘(ℝ, EightfoldCover)
              (f ∘ (P.chart j).symm) z (R₆ k)) ∂μ₆

/-- Data of a nonempty compact connected Hausdorff `6`-dimensional complex manifold `M` equipped
with a holomorphic map `f : M → ComplexTorus L` (by Remmert's proper mapping theorem and Chow's
theorem on the polarized abelian eightfold `ComplexTorus L`, pushing forward `[M]` to a non-negative
integer multiple of the fundamental cycle class `cl(f(M)) ∈ cl(CH²(ComplexTorus L)_ℚ)`). -/
structure HolomorphicSixfoldCycle (L : Submodule ℤ EightfoldCover) [DiscreteTopology L] where
  Carrier : Type
  topSpace : TopologicalSpace Carrier
  t2Space : @T2Space Carrier topSpace
  compactSpace : @CompactSpace Carrier topSpace
  connectedSpace : @ConnectedSpace Carrier topSpace
  nonempty_carrier : Nonempty Carrier
  chartedSpace : @ChartedSpace (Fin 6 → ℂ) _ Carrier topSpace
  isComplexManifold :
    @IsManifold ℂ _ (Fin 6 → ℂ) _ _ (Fin 6 → ℂ) _ 𝓘(ℂ, Fin 6 → ℂ) ∞ Carrier topSpace chartedSpace
  nonempty_pou :
    Nonempty (@ComplexChartPartitionOfUnity 6 Carrier topSpace chartedSpace)
  map : Carrier → ComplexTorus L
  holomorphic_map :
    letI : TopologicalSpace Carrier := topSpace
    letI : ChartedSpace (Fin 6 → ℂ) Carrier := chartedSpace
    letI : ChartedSpace EightfoldCover (ComplexTorus L) := torusChartedSpace L
    ContMDiff 𝓘(ℂ, Fin 6 → ℂ) 𝓘(ℂ, EightfoldCover) ∞ map

/-- `γ ∈ H⁴_dR(ComplexTorus L, ℂ)` is a rational linear combination of Poincaré-dual fundamental
classes `f_{i*}[M_i]` of holomorphic maps `f_i : M_i → ComplexTorus L` from nonempty compact
connected Hausdorff `6`-dimensional complex manifolds `M_i`, tested against every closed smooth
`12`-form `β` on `ComplexTorus L`. -/
def IsAlgebraicSixfoldCycleClass (L : Submodule ℤ EightfoldCover)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (γ : TorusDeRhamCohomology L 4) : Prop :=
  ∃ (m : ℕ) (q : Fin m → ℚ) (Z : Fin m → HolomorphicSixfoldCycle L),
    ∀ (P : ∀ i : Fin m,
        @ComplexChartPartitionOfUnity 6 (Z i).Carrier (Z i).topSpace (Z i).chartedSpace)
      (B : Module.Basis (Fin 8) ℂ EightfoldCover)
      (v : Module.Basis (Fin (8 * 2)) ℤ L)
      (β : ↥(torusClosedForms L 12)),
      (∑ i : Fin m,
        (q i : ℂ) *
          @sixfoldPullbackIntegral L _ (Z i).Carrier (Z i).topSpace (Z i).chartedSpace
            (Z i).map (P i) β.val) =
      orientedIntegralOnCohom L B v
        (torusCup L 4 12 γ ((torusExactForms L 12).mkQ β))

/-! ## 4. Headline Claim -/

namespace Claim

/-- **Algebraicity of Exceptional Quartic-CM Weil Classes on Simple Non-CM Abelian Eightfolds**:
There exists a polarized complex projective abelian eightfold `(ComplexTorus L, R)` carrying split
Weil-type multiplication `(S₅, J₄)` by the biquadratic CM field `K = ℚ(√5, i)` such that:
1. `ComplexTorus L` is **strictly simple** over `ℂ` (admits no proper nonzero complex subtorus) and
   **strictly non-CM**, with `dim_ℚ End⁰(ComplexTorus L) = 4` (`End⁰(ComplexTorus L) ≅ ℚ(√5, i)`);
2. `ComplexTorus L` has Picard rank `dim_ℚ Hdg¹(A, ℚ) = 2`, degree-`4` rational Hodge rank
   `dim_ℚ Hdg²(A, ℚ) = 7`, divisor-cup rank `dim_ℚ Lef²(A) = 3`, and `4`-dimensional `K`-determinant
   Weil space `dim_ℚ HW_K(A) = 4` decomposing `Hdg²(A, ℚ) = Lef²(A) ⊕ HW_K(A)` as an internal direct
   sum (`Lef²(A) ∩ HW_K(A) = {0}`);
3. Every rational Hodge `(2, 2)`-class `γ ∈ Hdg²(A, ℚ)` — and in particular every class in the
   `4`-dimensional exceptional quartic-CM Weil space `HW_K(A)` — is algebraic
   (`IsAlgebraicSixfoldCycleClass L γ`). -/
def weilClassesAlgebraicOnSimpleQuarticCMEightfold : Prop :=
  ∃ (L : Submodule ℤ EightfoldCover)
    (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L)
    (_ : T2Space (ComplexTorus L))
    (_ : CompactSpace (ComplexTorus L))
    (R : RiemannForm L)
    (S₅ J₄ : EightfoldCover →ₗ[ℂ] EightfoldCover),
    IsSplitQuarticCMPELData L R S₅ J₄ ∧
    (∀ U : Submodule ℂ EightfoldCover,
      letI : DiscreteTopology (sublattice L U) := sublattice_discrete L U
      IsZLattice ℝ (sublattice L U) → U = ⊥ ∨ U = ⊤) ∧
    Module.finrank ℚ (rationalEndomorphismSubspace L) = 4 ∧
    Module.finrank ℚ (torusRationalHodgeClasses L 1) = 2 ∧
    Module.finrank ℚ (torusRationalHodgeClasses L 2) = 7 ∧
    Module.finrank ℚ (divisorCupSubspace L) = 3 ∧
    Module.finrank ℚ (weilSubspace L S₅ J₄) = 4 ∧
    weilSubspace L S₅ J₄ ≤ torusRationalHodgeClasses L 2 ∧
    divisorCupSubspace L ⊓ weilSubspace L S₅ J₄ = ⊥ ∧
    divisorCupSubspace L ⊔ weilSubspace L S₅ J₄ = torusRationalHodgeClasses L 2 ∧
    (∀ γ : RationalDeRhamSpace L 4,
      γ ∈ torusRationalHodgeClasses L 2 →
      IsAlgebraicSixfoldCycleClass L (RestrictScalars.addEquiv ℚ ℂ _ γ))

end Claim

end TruthMines.Results.WeilClassesQuarticCMEightfolds
