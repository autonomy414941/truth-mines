/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Hodge.GradedPoincareDuality.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Truncated Mixed Hodge–Riemann Blowup Enlargement and Volume Polynomial Identities

For a finite-dimensional commutative graded Poincaré duality `ℝ`-algebra `(A, deg)` of formal
socle degree `d ≥ 2` and a nonempty open convex cone `K ⊆ A¹`, X. Zeng (*Inequalities for
intersection numbers from Hodge–Riemann relations*, `arXiv:2611.17841v1`, §§1, 4, 5.3,
Definitions 5.1 and 5.4, Proposition 5.6, and Remark 5.7(1)–(2); following P. Macias Marques,
C. McDaniel, and A. Seceleanu, *Int. Math. Res. Not.* 2025(13), `rnaf183`, Definition 2.7) studies
the degree-truncated mixed Hodge–Riemann condition `mixed (HR^{≤ k})` (`0 ≤ 2k ≤ d`) and the
associated cones of degree-`d` homogeneous volume polynomials in `n` variables
`S^d ⊆ ℝ[x₁, …, xₙ]`:

1. **Strict mixed-`(HR^{≤ k})` volume polynomials (`StrictMixedHRVolumePolys d k n`,
   `V̊^d_{HR^{≤ k}, n}`)**: volume polynomials
   `F(x₁, …, xₙ) = (1 / d!) deg_A((x₁ ℓ₁ + ⋯ + xₙ ℓₙ)^d)` of `n` linearly independent classes
   `ℓ₁, …, ℓₙ ∈ K` in a graded Poincaré duality `ℝ`-algebra `(A, deg, K)` of socle degree `d`
   satisfying `mixed (HR^{≤ k})`.
2. **Mixed-`(HR^{≤ k})` volume polynomials (`MixedHRVolumePolys d k n`, `V^d_{HR^{≤ k}, n}`)**:
   volume polynomials of `n` classes `ℓ₁, …, ℓₙ ∈ cl(K)` in the topological closure of `K ⊆ A¹`
   for `(A, deg, K)` satisfying `mixed (HR^{≤ k})`.
3. **Dimension-enlarged mixed-`(HR^{≤ k})` volume polynomials
   (`DimEnlargedMixedHRVolumePolys d k n`, `V'^d_{HR^{≤ k}, n}`)**: the subset of
   `V^d_{HR^{≤ k}, n}` where `(A, deg, K)` can be chosen with `n ≤ dim_ℝ A¹`.

When `k = ⌊d / 2⌋` (the full Kähler package), Adiprasito, Huh, and Katz (*Ann. of Math.* 188(2)
(2018), 381–452, Proposition 7.7) and Cattani (*Int. Math. Res. Not.* 2008, `rnn025`, Theorems 3.2
and 4.4) imply that the dual-numbers tensor extension `B = A ⊗_ℝ ℝ[x]/(x²)` and its colon blowup
quotient `C = B / ann_B(h + x)` (`h ∈ K`) preserve the full Kähler package while incrementing
`dim_ℝ C¹ = dim_ℝ A¹ + 1` and preserving `deg_C(ᾱ₁ ⋯ ᾱ_d) = deg_A(α₁ ⋯ α_d)`. In `arXiv:2611.17841v1`,
Remark 5.7(1) (p. 10), Zeng notes that for general truncation degree `k < ⌊d / 2⌋` it remained open
whether this blowup construction still preserves `mixed (HR^{≤ k})` (single-polarization Cattani
hyperplane descent from degree `d + 1` to `d` at degree `r = k` requires `(HR^{k + 1})` on the
ambient algebra, which genuinely fails when `(HR^{k + 1})` fails on `A`), leaving open whether
`V'^d_{HR^{≤ k}, n} = V^d_{HR^{≤ k}, n}` and whether `V^d_{HR^{≤ k}, n}` is contained in the
closure `cl(V̊^d_{HR^{≤ k}, n})` toward Remark 5.7(2).

This package specifies two results across all `d ≥ 2`, `0 ≤ 2k ≤ d`, and `n ≥ 0`:

* `Claim.truncated_mixed_hodge_riemann_blowup`: resolves `arXiv:2611.17841v1`, Remark 5.7(1) in the
  affirmative (and extends the `d ≥ 3` dimension count to all `d ≥ 2`), proving that for every
  `(A, KA)` of socle degree `d ≥ 2` satisfying `SatisfiesMixedHodgeRiemannUpTo A KA k` on an open
  convex cone `KA ⊆ A¹`, the dual-numbers extension `B = A ⊗_ℝ ℝ[x]/(x²)` with cone
  `KB = KA + ℝ_{>0} x` and the colon blowup quotient `C = B / ann_B(h + x)` (`cutGPDA B hx hpos`)
  with projected cone `KC` (`cutCone B hx KB hpos`) both satisfy truncated mixed Hard Lefschetz
  and truncated mixed Hodge–Riemann up to degree `k` on open convex cones, with
  `dim_ℝ C¹ = dim_ℝ A¹ + 1` and `deg_C(ᾱ₁ ⋯ ᾱ_d) = deg_A(α₁ ⋯ α_d)`.
* `Claim.truncated_mixed_hr_volume_polynomial_identities`: establishes
  `DimEnlargedMixedHRVolumePolys d k n = MixedHRVolumePolys d k n`
  (`V'^d_{HR^{≤ k}, n} = V^d_{HR^{≤ k}, n}`) and
  `closure (StrictMixedHRVolumePolys d k n) = closure (MixedHRVolumePolys d k n)`
  (`cl(V̊^d_{HR^{≤ k}, n}) = cl(V^d_{HR^{≤ k}, n})`) in `S^d`, completing the comparison diagram of
  `arXiv:2611.17841v1`, Proposition 5.6 and reducing Remark 5.7(2) purely to topological closedness
  of `V^d_{HR^{≤ k}, n}`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TruncatedHodgeRiemannBlowup

open TruthMines.Core.Geometry.Hodge.GradedPoincareDuality
open scoped BigOperators

/-- `K ⊆ A.piece 1` is a nonempty open convex positive cone in the canonical finite-dimensional
real vector-space topology (`moduleTopology ℝ (A.piece 1)`) (`arXiv:2611.17841v1`, §1, p. 1). -/
def IsOpenConvexCone {d : ℕ} (A : GradedPoincareDualityAlgebra d)
    (K : Set (A.piece 1)) : Prop :=
  K.Nonempty ∧
  @IsOpen (A.piece 1) (moduleTopology ℝ (A.piece 1)) K ∧
  Convex ℝ K ∧
  ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K

/-- Degree-truncated **mixed Hard Lefschetz property** up to degree `k` (`0 ≤ r ≤ k`, `2r ≤ d`):
for every `(d - 2r)`-tuple `L` in `U`, multiplication by `∏ i, L i` is a linear bijection
`A.piece r → A.piece (d - r)` (*IMRN* 2025 `rnaf183`, Definition 2.7; `arXiv:2611.17841v1`, §1). -/
def SatisfiesMixedHardLefschetzUpTo {d : ℕ} (A : GradedPoincareDualityAlgebra d)
    (U : Set (A.piece 1)) (k : ℕ) : Prop :=
  ∀ r : ℕ, r ≤ k → 2 * r ≤ d → ∀ L : Fin (d - 2 * r) → A.piece 1,
    (∀ i, L i ∈ U) →
      IsLefschetzMultiplier A r (∏ i : Fin (d - 2 * r), (L i : A.Carrier))

/-- Degree-truncated **mixed Hodge–Riemann property (`mixed (HR^{≤ k})`)** up to degree `k`
(`0 ≤ r ≤ k`, `2r ≤ d`): for every `L₀ ∈ U`, every `(d - 2r)`-tuple `L` in `U`, and every nonzero
mixed-primitive `z ∈ A.piece r` (`L₀ * (∏ i, L i) * z = 0`),
`(-1)^r * A.deg ((∏ i, L i) * z * z) > 0`
(*IMRN* 2025 `rnaf183`, Definition 2.7; `arXiv:2611.17841v1`, §4, p. 7). -/
def SatisfiesMixedHodgeRiemannUpTo {d : ℕ} (A : GradedPoincareDualityAlgebra d)
    (U : Set (A.piece 1)) (k : ℕ) : Prop :=
  ∀ r : ℕ, r ≤ k → 2 * r ≤ d →
    ∀ (L₀ : A.piece 1) (L : Fin (d - 2 * r) → A.piece 1),
      L₀ ∈ U → (∀ i, L i ∈ U) → ∀ z ∈ A.piece r,
        z ≠ 0 →
        (L₀ : A.Carrier) * (∏ i : Fin (d - 2 * r), (L i : A.Carrier)) * z = 0 →
          0 < (-1 : ℝ) ^ r *
            A.deg ((∏ i : Fin (d - 2 * r), (L i : A.Carrier)) * z * z)

/-- `(B, KB)` equipped with `(ι, x)` is the dual-numbers tensor extension
`B ≅ A ⊗_ℝ ℝ[x]/(x²)` of `(A, KA)` with degree-`1` cone `KB = KA + ℝ_{>0} x`
(`arXiv:2611.17841v1`, Remark 5.7(1), p. 10; Adiprasito–Huh–Katz, *Ann. of Math.* 188 (2018),
Proposition 7.7): `ι : A →ₐ[ℝ] B` is an `ℝ`-algebra homomorphism and `x ∈ B¹` satisfies `x² = 0`
such that `(u, v) ↦ ι u + ι v * x` is a bijection `A × A → B` respecting the grading
`B⁰ = A⁰ ⊗ 1`, `B^{j + 1} = (A^{j + 1} ⊗ 1) ⊕ (A^j ⊗ ℝ x)`, pulling back orientation degree as
`deg_B(ι u + ι v * x) = deg_A(v)`, and realizing `KB = {ι u + c x | u ∈ KA, c > 0}`. -/
def IsDualNumbersExtensionWith {d : ℕ}
    (A : GradedPoincareDualityAlgebra d) (KA : Set (A.piece 1))
    (B : GradedPoincareDualityAlgebra (d + 1)) (KB : Set (B.piece 1))
    (ι : A.Carrier →ₐ[ℝ] B.Carrier) (x : B.piece 1) : Prop :=
  (x : B.Carrier) ^ 2 = 0 ∧
  Function.Bijective (fun p : A.Carrier × A.Carrier =>
    ι p.1 + ι p.2 * (x : B.Carrier)) ∧
  (∀ p : A.Carrier × A.Carrier,
    ι p.1 + ι p.2 * (x : B.Carrier) ∈ B.piece 0 ↔
      p.1 ∈ A.piece 0 ∧ p.2 = 0) ∧
  (∀ (j : ℕ) (p : A.Carrier × A.Carrier),
    ι p.1 + ι p.2 * (x : B.Carrier) ∈ B.piece (j + 1) ↔
      p.1 ∈ A.piece (j + 1) ∧ p.2 ∈ A.piece j) ∧
  (∀ u v : A.Carrier, B.deg (ι u + ι v * (x : B.Carrier)) = A.deg v) ∧
  KB = {z : B.piece 1 | ∃ u ∈ KA, ∃ c : ℝ, 0 < c ∧
    (z : B.Carrier) = ι (u : A.Carrier) + c • (x : B.Carrier)}

/-- The homogeneous degree-`d` polynomial space `S^d ⊆ ℝ[x₁, …, xₙ]`
(`MvPolynomial.homogeneousSubmodule (Fin n) ℝ d`). -/
abbrev HomogeneousPolySpace (d n : ℕ) : Type :=
  ↥(MvPolynomial.homogeneousSubmodule (Fin n) ℝ d)

/-- The volume polynomial
`Q(x₁, …, xₙ) = (1 / d!) deg_A((x₁ χ₁ + ⋯ + xₙ χₙ)^d) ∈ ℝ[x₁, …, xₙ]`
associated to `χ₁, …, χₙ ∈ A¹` in a graded Poincaré duality `ℝ`-algebra `(A, deg)` of formal socle
degree `d` (`arXiv:2611.17841v1`, §4, p. 7). -/
noncomputable def gpdaVolumePoly {d n : ℕ} (A : GradedPoincareDualityAlgebra d)
    (χ : Fin n → A.piece 1) : MvPolynomial (Fin n) ℝ :=
  ((d.factorial : ℝ)⁻¹) •
    ∑ f : Fin d → Fin n,
      A.deg (∏ j : Fin d, (χ (f j) : A.Carrier)) •
        ∏ j : Fin d, MvPolynomial.X (f j)

/-- Strict volume polynomials `V̊^d_{HR^{≤ k}, n} ⊆ S^d` with respect to `mixed (HR^{≤ k})`:
volume polynomials of `n` linearly independent classes `ℓ₁, …, ℓₙ ∈ K` in a graded Poincaré
duality `ℝ`-algebra `(A, deg, K)` satisfying `IsOpenConvexCone A K` and
`SatisfiesMixedHodgeRiemannUpTo A K k` (`arXiv:2611.17841v1`, Definition 5.4(1), p. 9). -/
def StrictMixedHRVolumePolys (d k n : ℕ) : Set (HomogeneousPolySpace d n) :=
  {F | ∃ (A : GradedPoincareDualityAlgebra d) (K : Set (A.piece 1)),
    IsOpenConvexCone A K ∧
    SatisfiesMixedHodgeRiemannUpTo A K k ∧
    ∃ ℓ : Fin n → A.piece 1,
      (∀ i, ℓ i ∈ K) ∧
      LinearIndependent ℝ ℓ ∧
      (F : MvPolynomial (Fin n) ℝ) = gpdaVolumePoly A ℓ}

/-- Volume polynomials `V^d_{HR^{≤ k}, n} ⊆ S^d` with respect to `mixed (HR^{≤ k})`:
volume polynomials of `n` classes `ℓ₁, …, ℓₙ ∈ cl(K)` in the closure of `K ⊆ A¹` in a graded
Poincaré duality `ℝ`-algebra `(A, deg, K)` satisfying `IsOpenConvexCone A K` and
`SatisfiesMixedHodgeRiemannUpTo A K k` (`arXiv:2611.17841v1`, Definition 5.4(2), p. 9). -/
def MixedHRVolumePolys (d k n : ℕ) : Set (HomogeneousPolySpace d n) :=
  {F | ∃ (A : GradedPoincareDualityAlgebra d) (K : Set (A.piece 1)),
    IsOpenConvexCone A K ∧
    SatisfiesMixedHodgeRiemannUpTo A K k ∧
    ∃ ℓ : Fin n → A.piece 1,
      (∀ i, ℓ i ∈ @closure (A.piece 1) (moduleTopology ℝ (A.piece 1)) K) ∧
      (F : MvPolynomial (Fin n) ℝ) = gpdaVolumePoly A ℓ}

/-- Dimension-enlarged subset `V'^d_{HR^{≤ k}, n} ⊆ V^d_{HR^{≤ k}, n} ⊆ S^d` where `(A, deg, K)`
can be chosen with `n ≤ dim_ℝ A¹` (`arXiv:2611.17841v1`, Definition 5.4(2), p. 9). -/
def DimEnlargedMixedHRVolumePolys (d k n : ℕ) : Set (HomogeneousPolySpace d n) :=
  {F | ∃ (A : GradedPoincareDualityAlgebra d) (K : Set (A.piece 1)),
    IsOpenConvexCone A K ∧
    SatisfiesMixedHodgeRiemannUpTo A K k ∧
    n ≤ Module.finrank ℝ (A.piece 1) ∧
    ∃ ℓ : Fin n → A.piece 1,
      (∀ i, ℓ i ∈ @closure (A.piece 1) (moduleTopology ℝ (A.piece 1)) K) ∧
      (F : MvPolynomial (Fin n) ℝ) = gpdaVolumePoly A ℓ}

/-- **Affirmative Resolution of `arXiv:2611.17841v1`, Remark 5.7(1) (Truncated Mixed Hodge–Riemann
Blowup Enlargement)**:
For every formal socle degree `d ≥ 2`, every truncation degree `k` with `2k ≤ d`, every graded
Poincaré duality `ℝ`-algebra `A` of socle degree `d`, and every nonempty open convex cone
`KA ⊆ A¹` satisfying `SatisfiesMixedHodgeRiemannUpTo A KA k`:
1. The dual-numbers tensor extension `(B, KB)` (`B ≅ A ⊗_ℝ ℝ[x]/(x²)`, `KB = KA + ℝ_{>0} x`)
   exists, and every such extension satisfies `IsOpenConvexCone B KB`,
   `SatisfiesMixedHardLefschetzUpTo B KB k`, and `SatisfiesMixedHodgeRiemannUpTo B KB k`;
2. For every `h ∈ KA`, `h + x` lies in `B¹` with `0 < deg_B((h + x)^{d + 1})`, and the colon
   blowup quotient `C = cutGPDA B (h + x) hpos` (`B / ann_B(h + x)`) with projected cone
   `KC = cutCone B (h + x) KB hpos` satisfies `IsOpenConvexCone C KC`,
   `SatisfiesMixedHardLefschetzUpTo C KC k`, and `SatisfiesMixedHodgeRiemannUpTo C KC k`, with
   `dim_ℝ C¹ = dim_ℝ A¹ + 1` and `deg_C(ᾱ₁ ⋯ ᾱ_d) = deg_A(α₁ ⋯ α_d)` for all `α₁, …, α_d ∈ A¹`. -/
def Claim.truncated_mixed_hodge_riemann_blowup : Prop :=
  ∀ (d k : ℕ), 2 ≤ d → 2 * k ≤ d →
    ∀ (A : GradedPoincareDualityAlgebra d) (KA : Set (A.piece 1)),
      IsOpenConvexCone A KA →
      SatisfiesMixedHodgeRiemannUpTo A KA k →
        (∃ (B : GradedPoincareDualityAlgebra (d + 1)) (KB : Set (B.piece 1))
          (ι : A.Carrier →ₐ[ℝ] B.Carrier) (x : B.piece 1),
          IsDualNumbersExtensionWith A KA B KB ι x) ∧
        ∀ (B : GradedPoincareDualityAlgebra (d + 1)) (KB : Set (B.piece 1))
          (ι : A.Carrier →ₐ[ℝ] B.Carrier) (x : B.piece 1),
          IsDualNumbersExtensionWith A KA B KB ι x →
            IsOpenConvexCone B KB ∧
            SatisfiesMixedHardLefschetzUpTo B KB k ∧
            SatisfiesMixedHodgeRiemannUpTo B KB k ∧
            ∀ (h : A.piece 1), h ∈ KA →
              (∃ hx : B.piece 1, (hx : B.Carrier) = ι (h : A.Carrier) + (x : B.Carrier)) ∧
              ∀ (hx : B.piece 1),
                (hx : B.Carrier) = ι (h : A.Carrier) + (x : B.Carrier) →
                  ∃ hpos : 0 < B.deg ((hx : B.Carrier) ^ (d + 1)),
                    let C := cutGPDA B hx hpos
                    let KC := cutCone B hx KB hpos
                    IsOpenConvexCone C KC ∧
                    SatisfiesMixedHardLefschetzUpTo C KC k ∧
                    SatisfiesMixedHodgeRiemannUpTo C KC k ∧
                    Module.finrank ℝ (C.piece 1) = Module.finrank ℝ (A.piece 1) + 1 ∧
                    ∀ α : Fin d → A.piece 1,
                      C.deg (∏ i : Fin d, cutMk B hx (ι (α i : A.Carrier))) =
                        A.deg (∏ i : Fin d, (α i : A.Carrier))

/-- **Mixed-`(HR^{≤ k})` Volume Polynomial Enlargement and Strict-Volume Closure Identity
(`arXiv:2611.17841v1`, Proposition 5.6 and Remark 5.7(1)–(2))**:
For every formal socle degree `d ≥ 2`, every truncation degree `k` with `2k ≤ d`, and every number
of variables `n : ℕ`, the dimension-enlarged mixed-`(HR^{≤ k})` volume polynomial set coincides
with the full mixed-`(HR^{≤ k})` volume polynomial set (`V'^d_{HR^{≤ k}, n} = V^d_{HR^{≤ k}, n}`),
and the topological closure in `S^d` (`moduleTopology ℝ (HomogeneousPolySpace d n)`) of the strict
mixed-`(HR^{≤ k})` volume polynomials coincides with the closure of all mixed-`(HR^{≤ k})` volume
polynomials (`cl(V̊^d_{HR^{≤ k}, n}) = cl(V^d_{HR^{≤ k}, n})`). -/
def Claim.truncated_mixed_hr_volume_polynomial_identities : Prop :=
  ∀ (d k n : ℕ), 2 ≤ d → 2 * k ≤ d →
    DimEnlargedMixedHRVolumePolys d k n = MixedHRVolumePolys d k n ∧
    @closure (HomogeneousPolySpace d n) (moduleTopology ℝ (HomogeneousPolySpace d n))
        (StrictMixedHRVolumePolys d k n) =
      @closure (HomogeneousPolySpace d n) (moduleTopology ℝ (HomogeneousPolySpace d n))
        (MixedHRVolumePolys d k n)

end TruthMines.Results.TruncatedHodgeRiemannBlowup
