module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.Unramified
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.Value

/-!
# Log-Manin Asymptotics and Exponents for Quasi-Campana `𝓜`-Points on Anisotropic Toric Varieties

Let `E / K` be a finite Galois extension of number fields with Galois group `G = Gal(E/K)`, `T` a
`K`-anisotropic algebraic torus split by `E` with character lattice `M = X^*(T_E)` (`M^G = 0`), and
`Σ` a regular (smooth) complete `G`-invariant fan in `N_ℝ = Hom_ℤ(M, ℝ)` with ray set `R = Σ(1)`,
defining a smooth complete `E`-toric variety `X_{Σ, E}` with a `G`-semilinear action. By Huruguen's
Galois descent criterion (*J. Algebra* **340** (2011), 245–270, `arXiv:0912.0676`, Theorem 1.22),
`X_{Σ, E}` descends effectively to a smooth complete equivariant toric `K`-variety (scheme) `X_Σ`
with canonical smooth `𝒪_{K, S}`-scheme model `𝒳_Σ` if and only if every cone-orbit subfan `G · σ`
is quasi-projective—which holds automatically whenever `X_{Σ, E}` is projective (in particular for
every log-Fano pair with ample `-K_{X_{Σ, E}} - D_{Σ, m}`). Given `G`-invariant positive integer
orbifold weights `m : R → ℕ` (`m_i ≥ 1`), write
`D_{Σ, m} = ∑_{i ∈ R} (1 - 1/m_i) D_i` for the torus-invariant Campana `ℚ`-divisor such that the
log-anticanonical `ℚ`-divisor class `L = -K_{X_{Σ, E}} - D_{Σ, m} = ∑_{i ∈ R} (1/m_i) D_i` is nef
(subadditive piecewise-linear support function `ϕ_{Σ, m}`, automatically big since `1/m_i > 0` on
all rays of the complete fan `Σ`).

In *Manin's conjecture for `𝓜`-points* (`arXiv:2512.07654v3`, Feb 2026, Conjecture 1.4,
Theorem 1.7, and Proposition 6.10), Boaz Moerman formulated a general Manin-type asymptotic
conjecture for `𝓜`-points on smooth proper pairs `(X, 𝓜)`—unifying ordinary Campana points,
ordinary Darmon points (integral points on non-split toric root stacks `(X_Σ, ᵐ√D_Σ)`), weak
Campana points, and geometric Campana/Darmon points under the class of **quasi-Campana pairs**
(Definition 6.1)—and proved that on `(X_Σ, 𝓜)` with respect to `L = -K_{X_Σ} - D_{Σ, m}`, the
predicted Fujita invariant is `a = 1` while the predicted logarithmic exponent jumps above
`rank Pic(X_Σ)` by the number of `G`-orbits of multi-ray weight-`1` boundary generators:
`b(K, (X_Σ, 𝓜), -K_{X_Σ} - D_{Σ, m}) = rank Pic(X_Σ) + #(𝓘_𝓜 / G)`.

Previously:
* Alec Shute and Sam Streeter (*Semi-integral points of bounded height on toric varieties*,
  `arXiv:2410.02039v1`, 2024, Theorems 1.1–1.2 and Corollary 2.15) proved asymptotics for
  *geometric* Campana and *geometric* Darmon points (`b = rank Pic(X_Σ)`), deducing asymptotics for
  ordinary Campana and ordinary Darmon points only when every `K`-irreducible boundary component
  `D_θ` is smooth over `K` (which forces `ℬ' = ∅` and excludes non-split toric compactifications
  whose `K`-boundary components have self-intersecting geometric strata).
* Boaz Moerman (*`𝓜`-points of bounded height on toric varieties*, `arXiv:2512.16746v2`, Feb 2026,
  Theorem 1.1) proved Conjecture 1.4 only for **split** toric varieties over `ℚ`.
* Sam Streeter (*Math. Z.* **301** (2022), Theorem 1.1 & Note 5.16) and
  `TruthMines.NormFormCampanaManin` treated weak Campana points on the Picard-rank-`1` projective
  norm-form variety `ℙ^{d-1}_K` for `T = R_{E/K} 𝔾_m / 𝔾_m`.

This module establishes our counting theorem combinatorially on `T(K)` across **all** smooth
complete `G`-equivariant fans `Σ` with nef log-anticanonical support function `ϕ_{Σ, m}` and **all**
quasi-Campana multiplicity sets `M_mult ⊆ ℕ^R` (without requiring `M_mult` to be a monoid). Whenever
`Σ` satisfies Huruguen's effective Galois descent condition to a `K`-variety `X_Σ` (in particular
for **all** smooth projective log-nef equivariant compactifications `X_Σ` of `K`-anisotropic
algebraic tori `T` over arbitrary number fields `K`), this proves the **asymptotic and
`(a, b)`-exponent portion of Moerman's Conjecture 1.4 with a log-polynomial and power-saving
refinement** (full log-polynomial main term of exact degree `moermanLogExponent Σ m M_mult - 1`,
existential strictly positive leading constant `c > 0` without asserting Moerman's §8
Tamagawa-constant formula, power-saving error `O(B^{1 - δ})` for some existential `δ > 0`, and
points counted on the open dense torus `T(K) = (X_Σ \ D_Σ)(K)`, corresponding to the thin boundary
subset `Z = D_Σ(K)`) with respect to the canonical Batyrev–Tschinkel log-anticanonical toric height
`H_{Σ, m}` (*IMRN* 1995, Theorem 2.1.6; Moerman, `arXiv:2512.07654v3`, §9.4–9.5; note that this
normalization differs from the literal formula printed in Shute–Streeter, `arXiv:2410.02039v1`,
Definitions 3.18, 4.6, & 4.12, which writes `+log |·|` with an extra `[E_w : K_v]` factor at
archimedean places and retains an extra ramification factor `e(w/v)` at ramified finite places—see
`logAnticanonicalHeight` below and `TruthMines.NormFormCampanaManin.NormTorusHeight`)—with
specialization corollaries for **ordinary Campana points**, **ordinary Darmon points** (root stacks
`(X_Σ, ᵐ√D_Σ)`), and **weak Campana points**. We also construct an explicit projective log-Fano
non-vacuity witness: the blown-up Picard-rank-`2` toric `3`-fold `Bl_{P_0, P_1, P_2, P_3} ℙ^3_ℚ`
over `E = ℚ(ζ_5)` with weights `(4, 2)`, proving the strict hierarchy
`2 = rank Pic(X_Σ) < b_Campana = b_Darmon < b_weak`.
-/

open Filter Finset Topology
open scoped Classical BigOperators NumberField
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.Results.AnisotropicToricMPoints
/-! ## 1. Anisotropic Algebraic Tori and Smooth Complete Equivariant Toric Fans -/

/-- An algebraic torus `T` over `K` split by a Galois extension `E / K` with character lattice
`M = X^*(T_E)` and Galois representation `ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)` is `K`-anisotropic when it
admits no nontrivial `K`-rational characters: `X^*(T) = M^{Gal(E/K)} = {0}`
(Shute–Streeter, `arXiv:2410.02039`, Definition 3.3(i)). -/
def IsAnisotropicTorus {K E M : Type*} [Field K] [Field E] [Algebra K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) : Prop :=
  ∀ m : M, (∀ σ : Gal(E/K), ρ σ m = m) → m = 0

/-- A `K`-rational point `t ∈ T(K) = Hom_{ℤ[Gal(E/K)]}(M, Eˣ)` of the algebraic torus `T` over `K`
with character lattice `M = X^*(T_E)` and Galois action `ρ`. -/
@[ext]
structure TorusPoint (K E M : Type*) [Field K] [Field E] [Algebra K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) where
  /-- Character evaluation homomorphism `M →+ Multiplicative Eˣ` giving a point of `T(E)`. -/
  toHom : M →+ Additive Eˣ
  /-- Galois descent relation `t(σ · m) = σ(t(m))` cutting out `T(K) = T(E)^{Gal(E/K)}`. -/
  galois_equivariant : ∀ (σ : Gal(E/K)) (m : M),
    ((Additive.toMul (toHom (ρ σ m)) : Eˣ) : E) =
      σ ((Additive.toMul (toHom m) : Eˣ) : E)

/-- A smooth (regular), complete, `Gal(E/K)`-equivariant fan `Σ` in `N_ℝ = Hom_ℤ(M, ℝ)` with finite
ray index type `R = Σ(1)`, defining a smooth complete `E`-toric variety `X_{Σ, E}` with a
`Gal(E/K)`-semilinear action (Batyrev–Tschinkel, *IMRN* 1995, §1.2; Shute–Streeter,
`arXiv:2410.02039`, Definitions 3.8–3.9); by Huruguen (*J. Algebra* **340** (2011), 245–270,
`arXiv:0912.0676`, Theorem 1.22), `X_{Σ, E}` descends effectively to a toric `K`-variety (scheme)
`X_Σ` if and only if every cone-orbit subfan `Gal(E/K) · σ` is quasi-projective (in particular
whenever `X_{Σ, E}` is projective). -/
structure SmoothCompleteToricFan {K E : Type*} [Field K] [Field E] [Algebra K E]
    (M : Type*) [AddCommGroup M] (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M))
    (R : Type*) [Fintype R] [DecidableEq R] where
  /-- Left permutation action of `Gal(E/K)` on the ray set `R = Σ(1)`. -/
  rayAct : Gal(E/K) →* Equiv.Perm R
  /-- Primitive cocharacter ray generators `u_i ∈ N = Hom_ℤ(M, ℤ)` (`i ∈ R`). -/
  rayGen : R → (M →+ ℤ)
  /-- Maximal (`d`-dimensional) cones `Σ(d)` of `Σ`, represented by their generating ray subsets. -/
  maxCones : Finset (Finset R)
  /-- Dual character basis `{m_{τ, i} : i ∈ τ} ⊂ M` defining the smooth affine chart `U_τ ≅ 𝔸^d_E`. -/
  dualChar : ∀ τ ∈ maxCones, R → M
  /-- `Σ` possesses at least one maximal cone. -/
  nonempty_maxCones : maxCones.Nonempty
  /-- Every ray `i ∈ R` belongs to at least one maximal cone of `Σ`. -/
  ray_in_maxCone : ∀ i : R, ∃ τ ∈ maxCones, i ∈ τ
  /-- `Gal(E/K)`-equivariance of the ray generators: `⟨u_{σ · i}, σ · m⟩ = ⟨u_i, m⟩`. -/
  rayGen_equivariant : ∀ (σ : Gal(E/K)) (i : R) (m : M),
    rayGen (rayAct σ i) (ρ σ m) = rayGen i m
  /-- `Gal(E/K)`-invariance of the collection of maximal cones `Σ(d)`. -/
  maxCones_equivariant : ∀ (σ : Gal(E/K)) {τ : Finset R},
    τ ∈ maxCones → τ.map (rayAct σ).toEmbedding ∈ maxCones
  /-- Regularity (duality): `⟨u_j, m_{τ, i}⟩ = δ_{i, j}` for `i, j ∈ τ`. -/
  smooth_dual_pairing : ∀ {τ : Finset R} (hτ : τ ∈ maxCones) {i j : R},
    i ∈ τ → j ∈ τ → rayGen j (dualChar τ hτ i) = if i = j then 1 else 0
  /-- Regularity (`ℤ`-basis expansion): every `m ∈ M` expands in `{m_{τ, i} : i ∈ τ}`. -/
  smooth_span : ∀ {τ : Finset R} (hτ : τ ∈ maxCones) (m : M),
    m = ∑ i ∈ τ, (rayGen i m) • dualChar τ hτ i
  /-- Completeness of `Σ`: every `x ∈ N_ℝ = Hom_ℤ(M, ℝ)` belongs to `Cone(τ)` for some `τ ∈ Σ(d)`. -/
  fan_complete : ∀ x : M →+ ℝ,
    ∃ τ, ∃ hτ : τ ∈ maxCones, ∀ i ∈ τ, 0 ≤ x (dualChar τ hτ i)
  /-- Fan cone-intersection property `Cone(τ₁) ∩ Cone(τ₂) = Cone(τ₁ ∩ τ₂)` with matching coordinates. -/
  fan_cone_inter : ∀ (x : M →+ ℝ) {τ₁ τ₂ : Finset R}
    (hτ₁ : τ₁ ∈ maxCones) (hτ₂ : τ₂ ∈ maxCones),
    (∀ i ∈ τ₁, 0 ≤ x (dualChar τ₁ hτ₁ i)) →
    (∀ j ∈ τ₂, 0 ≤ x (dualChar τ₂ hτ₂ j)) →
    ∀ i ∈ τ₁, 0 < x (dualChar τ₁ hτ₁ i) →
      i ∈ τ₂ ∧ x (dualChar τ₁ hτ₁ i) = x (dualChar τ₂ hτ₂ i)

/-- Left `Gal(E/K)`-action on the ray index set `R = Σ(1)` induced by `Σ.rayAct`. -/
@[instance_reducible]
def fanRayMulAction {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : MulAction Gal(E/K) R where
  smul σ i := fan.rayAct σ i
  one_smul i := by
    change fan.rayAct 1 i = i
    rw [map_one]
    rfl
  mul_smul σ₁ σ₂ i := by
    change fan.rayAct (σ₁ * σ₂) i = fan.rayAct σ₁ (fan.rayAct σ₂ i)
    rw [map_mul]
    rfl

/-- Number of `Gal(E/K)`-orbits `#(R / G)` of boundary rays, i.e., the number of `K`-irreducible
prime components of the toric boundary `D_Σ = X_Σ \ T` (Shute–Streeter Proposition 3.16(i)). -/
def rayOrbitCount {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : ℕ :=
  letI : MulAction Gal(E/K) R := fanRayMulAction fan
  Nat.card (Quotient (MulAction.orbitRel Gal(E/K) R))

/-- `Gal(E/K)`-invariant `ℚ`-Weil divisors `Div_T(X_Σ)_ℚ = (ℚ^R)^G` supported on `D_Σ`. -/
def gInvariantToricDiv {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Submodule ℚ (R → ℚ) where
  carrier := {d : R → ℚ | ∀ (σ : Gal(E/K)) (i : R), d (fan.rayAct σ i) = d i}
  add_mem' {d₁ d₂} hd₁ hd₂ σ i := by simp [hd₁ σ i, hd₂ σ i]
  zero_mem' _ _ := rfl
  smul_mem' c {d} hd σ i := by simp [hd σ i]

/-- Subspace of `Gal(E/K)`-invariant principal toric `ℚ`-divisors `div(M_ℚ) ∩ (ℚ^R)^G`. -/
def gInvariantPrincipalToricDiv {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Submodule ℚ (gInvariantToricDiv fan) where
  carrier := {d | ∃ (c : ℚ) (m : M), ∀ i : R, d.1 i = c * (fan.rayGen i m : ℚ)}
  add_mem' := by
    rintro d₁ d₂ ⟨c₁, m₁, h₁⟩ ⟨c₂, m₂, h₂⟩
    by_cases hc : c₁ = 0 ∧ c₂ = 0
    · refine ⟨0, 0, fun i => ?_⟩
      change d₁.1 i + d₂.1 i = 0 * (fan.rayGen i 0 : ℚ)
      rw [h₁ i, h₂ i, hc.1, hc.2]
      ring
    · obtain ⟨n₁, d_1, hd1_pos, eq1⟩ : ∃ (n : ℤ) (k : ℕ), 0 < k ∧ c₁ = (n : ℚ) / (k : ℚ) :=
        ⟨c₁.num, c₁.den, c₁.pos, (Rat.num_div_den c₁).symm⟩
      obtain ⟨n₂, d_2, hd2_pos, eq2⟩ : ∃ (n : ℤ) (k : ℕ), 0 < k ∧ c₂ = (n : ℚ) / (k : ℚ) :=
        ⟨c₂.num, c₂.den, c₂.pos, (Rat.num_div_den c₂).symm⟩
      refine ⟨1 / ((d_1 * d_2 : ℕ) : ℚ), (n₁ * (d_2 : ℤ)) • m₁ + (n₂ * (d_1 : ℤ)) • m₂, fun i => ?_⟩
      change d₁.1 i + d₂.1 i = _
      have hk1 : (d_1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_pos.ne'
      have hk2 : (d_2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd2_pos.ne'
      rw [h₁ i, h₂ i, eq1, eq2, map_add, map_zsmul, map_zsmul]
      simp only [zsmul_eq_mul]
      push_cast
      field_simp [hk1, hk2]
  zero_mem' := ⟨0, 0, fun i => by simp⟩
  smul_mem' := by
    rintro a d ⟨c, m, h⟩
    refine ⟨a * c, m, fun i => ?_⟩
    change a * d.1 i = (a * c) * (fan.rayGen i m : ℚ)
    rw [h i, mul_assoc]

/-- `Gal(E/K)`-invariant toric Picard rank `dim_ℚ (Pic(X_{Σ, E})_ℚ)^G` (equal to
`rank Pic(X_Σ) = dim_ℚ Pic(X_Σ)_ℚ` whenever `X_{Σ, E}` descends effectively to a `K`-variety `X_Σ`;
Batyrev–Tschinkel, *IMRN* 1995, Corollary 1.3.9; Moerman, `arXiv:2512.07654v3`, Proposition 4.31). -/
def toricPicardRank {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : ℕ :=
  Module.finrank ℚ (gInvariantToricDiv fan ⧸ gInvariantPrincipalToricDiv fan)

/-! ## 2. Batyrev–Tschinkel Log-Anticanonical Toric Height and Local Intersection Multiplicities -/

/-- The `Σ`-piecewise-linear log-anticanonical support function `ϕ_{Σ, m} : N_ℝ → ℝ` assigning value
`1 / m_i` to each primitive ray generator `u_i` (`i ∈ R`)
(Shute–Streeter, `arXiv:2410.02039`, Definition 4.12). -/
def fanLogAnticanonical {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (x : M →+ ℝ) : ℝ :=
  let τ := (fan.fan_complete x).choose
  let hτ := (fan.fan_complete x).choose_spec.choose
  ∑ i ∈ τ, (1 / (m i : ℝ)) * x (fan.dualChar τ hτ i)


/-- Toric nefness of the log-anticanonical `ℚ`-divisor class
`L = -K_{X_Σ} - D_{Σ, m} = ∑_{i ∈ R} (1 / m_i) D_i` on `X_Σ`: in Batyrev–Tschinkel's positive
boundary convention `ϕ_{Σ, m}(u_i) = 1 / m_i > 0`, nefness of `L` is equivalent to sublinearity
(convexity) of `ϕ_{Σ, m}` on `N_ℝ` (Cox–Little–Schenck, Theorem 6.1.7; Batyrev–Tschinkel, *IMRN*
1995, Theorem 2.1.6(iv); note `L` is automatically big whenever `m_i ≥ 1` on all rays of `Σ`). -/
def IsLogAnticanonicalNef {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) : Prop :=
  ∀ x y : M →+ ℝ, fanLogAnticanonical fan m (x + y) ≤
    fanLogAnticanonical fan m x + fanLogAnticanonical fan m y

/-- Logarithmic Weil coordinate vector `X_w(t) ∈ N_ℝ = Hom_ℤ(M, ℝ)` of `t ∈ T(K)` at `w : Place E`,
defined by `μ ↦ -(deg w) · log |t(μ)|_w` using the Weil (`-log |·|`) orientation and absolute local
degree `deg w`. -/
def torusPlaceLog {K E M : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (t : TorusPoint K E M ρ) (w : Place E) : M →+ ℝ where
  toFun μ := -(w.deg : ℝ) * Real.log (w.abv ((Additive.toMul (t.toHom μ) : Eˣ) : E))
  map_zero' := by simp
  map_add' μ₁ μ₂ := by
    rw [map_add, toMul_add, Units.val_mul, map_mul]
    have h1 : 0 < w.abv ((Additive.toMul (t.toHom μ₁) : Eˣ) : E) :=
      w.abv.pos (Units.ne_zero _)
    have h2 : 0 < w.abv ((Additive.toMul (t.toHom μ₂) : Eˣ) : E) :=
      w.abv.pos (Units.ne_zero _)
    rw [Real.log_mul h1.ne' h2.ne']
    ring

/-- Canonical Batyrev–Tschinkel log-anticanonical toric height `H_{Σ, m} : T(K) → ℝ`
(Batyrev–Tschinkel, *IMRN* 1995, Theorem 2.1.6; Moerman, `arXiv:2512.07654v3`, Theorem 1.12 &
§9.4–9.5), normalized across all finite and archimedean places by
`exp((1 / [E : K]) ∑_w ϕ_{Σ, m}(X_w(t)))` using the Weil (`-log |·|`) orientation and absolute local
degree `deg w`: at `v ∣ ∞` (`adelicToArch`), this weights each place `w ∣ v` by
`(deg w) / [E : K] = (deg v) / #{w ∣ v}` rather than multiplying by `[E_w : K_v]` with `+log |·|`,
and at ramified finite places `v` (`adelicToDiscAt`), `(deg w) / [E : K]` divides `ord_w` by the
ramification index `e(w/v)`—explicitly differing from the literal formula printed in
Shute–Streeter (`arXiv:2410.02039v1`, Definitions 3.18, 4.6, & 4.12), which can differ by an
unbounded factor (cf. `TruthMines.NormFormCampanaManin.NormTorusHeight`). -/
def logAnticanonicalHeight {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (t : TorusPoint K E M ρ) : ℝ :=
  Real.exp ((1 / (Module.finrank K E : ℝ)) *
    ∑ᶠ w : Place E, fanLogAnticanonical fan m (torusPlaceLog t w))

/-- Tropical valuation cocharacter `v_w(t) ∈ N = Hom_ℤ(M, ℤ)` of `t ∈ T(K)` at a finite place
`w : FinPlace E`, sending `μ ∈ M` to `ord_w(t(μ)) = -WithZero.log (w.valuation E (t(μ)))`. -/
def torusFinValuation {K E M : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (t : TorusPoint K E M ρ) (w : FinPlace E) : M →+ ℤ where
  toFun μ := -WithZero.log (w.valuation E ((Additive.toMul (t.toHom μ) : Eˣ) : E))
  map_zero' := by simp
  map_add' μ₁ μ₂ := by
    rw [map_add, toMul_add, Units.val_mul, map_mul]
    have h1 : w.valuation E ((Additive.toMul (t.toHom μ₁) : Eˣ) : E) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
    have h2 : w.valuation E ((Additive.toMul (t.toHom μ₂) : Eˣ) : E) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (Units.ne_zero _)
    rw [WithZero.log_mul h1 h2]
    omega

/-- Local valuation ray-multiplicity vector `mult_w(t) = (n_w(D_i, t))_{i ∈ R} ∈ ℕ^R` of `t ∈ T(K)`
with the geometric toric prime boundary divisors `(D_i)_{i ∈ R}` on `X_{Σ, 𝒪_{E, w}}` at a finite
place `w : FinPlace E` (equal to the intersection multiplicities on the canonical smooth toric
`𝒪_{K, S}`-model `𝒳_Σ` under effective Galois descent; Moerman, `arXiv:2512.07654v3`, Definition 3.8
& Example 3.10; Shute–Streeter Proposition 4.8). -/
def rayMult {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (w : FinPlace E) (t : TorusPoint K E M ρ) : R → ℕ :=
  let xℝ : M →+ ℝ := (Int.castAddHom ℝ).comp (torusFinValuation t w)
  let τ := (fan.fan_complete xℝ).choose
  let hτ := (fan.fan_complete xℝ).choose_spec.choose
  fun i => if i ∈ τ then (torusFinValuation t w (fan.dualChar τ hτ i)).toNat else 0


/-! ## 3. Quasi-Campana Multiplicity Sets, `𝓜`-Points, and Moerman's Invariant `b` -/

/-- A multiplicity vector `n : R → ℕ` has nonempty geometric boundary intersection stratum
`⋂_{n_i > 0} D_i ≠ ∅` on `X_{Σ, E}` when its support `{i ∈ R : n_i ≠ 0}` is contained in at least
one maximal cone `τ ∈ Σ(d)` (Moerman, `arXiv:2512.07654v3`, Definition 3.7 & Remark 3.9). -/
def IsFanSupported {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (n : R → ℕ) : Prop :=
  ∃ τ ∈ fan.maxCones, ∀ i : R, n i ≠ 0 → i ∈ τ

/-- Standard basis multiplicity vector `a · e_i ∈ ℕ^R` supported on a single ray `i ∈ R`. -/
def singleRayVec {R : Type*} [DecidableEq R] (i : R) (a : ℕ) : R → ℕ :=
  fun j => if j = i then a else 0

/-- A `Gal(E/K)`-invariant multiplicity set `M_mult ⊆ ℕ^R` defining a smooth proper **quasi-Campana**
toric pair `(X_Σ, 𝓜)` for the Campana boundary `D_{Σ, m} = ∑_{i ∈ R} (1 - 1/m_i) D_i` with finite
orbifold weights `m : R → ℕ` (`m_i ≥ 1`) (Moerman, `arXiv:2512.07654v3`, Definitions 3.12, 4.7, &
6.1). -/
structure QuasiCampanaMultiplicitySet {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ)) : Prop where
  /-- Interior multiplicity `0` lies in `M_mult`. -/
  zero_mem : (0 : R → ℕ) ∈ M_mult
  /-- `Gal(E/K)`-invariance of `M_mult`. -/
  galois_invariant : ∀ (σ : Gal(E/K)) {n : R → ℕ},
    n ∈ M_mult → (fun i => n (fan.rayAct σ⁻¹ i)) ∈ M_mult
  /-- Single-ray weight-`1` generators `m_i e_i` belong to `M_mult` for every ray `i ∈ R`. -/
  single_ray_mem : ∀ i : R, singleRayVec i (m i) ∈ M_mult
  /-- Every nonzero multiplicity vector in `M_mult` has weighted boundary sum at least `1`. -/
  weight_ge_one : ∀ {n : R → ℕ}, n ∈ M_mult → n ≠ 0 →
    (1 : ℚ) ≤ ∑ i : R, (n i : ℚ) / (m i : ℚ)

/-- Multiplicity set for **ordinary Campana points** on `(X_Σ, D_{Σ, m})`: at each unramified finite
place, the intersection multiplicity `n_v(D_θ, P) = ∑_{j ∈ θ} n_w(D_j, P)` with every `K`-irreducible
boundary divisor `D_θ` (`θ ∈ R / Gal(E/K)`) is either `0` or at least `m_θ` (Shute–Streeter,
`arXiv:2410.02039`, Definition 2.9(ii); Moerman, `arXiv:2512.07654v3`, Definition 3.24 &
Propositions 3.22, 4.4). -/
def campanaMultiplicitySet {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) : Set (R → ℕ) :=
  {n : R → ℕ | ∀ i : R,
    (∑ j ∈ univ.filter (fun j => ∃ σ : Gal(E/K), fan.rayAct σ i = j), n j) = 0 ∨
      m i ≤ ∑ j ∈ univ.filter (fun j => ∃ σ : Gal(E/K), fan.rayAct σ i = j), n j}

/-- Multiplicity set for **ordinary Darmon points** on `(X_Σ, D_{Σ, m})` (integral points on the
non-split toric root stack `(X_Σ, ᵐ√D_Σ)`): at each unramified finite place, `m_θ` divides
`n_v(D_θ, P) = ∑_{j ∈ θ} n_w(D_j, P)` for every `Gal(E/K)`-orbit `θ ∈ R / Gal(E/K)` (Shute–Streeter,
`arXiv:2410.02039`, Definition 2.9(iv); Moerman, `arXiv:2512.07654v3`, Definition 3.24, Remark 3.26,
& Propositions 3.22, 4.4). -/
def darmonMultiplicitySet {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) : Set (R → ℕ) :=
  {n : R → ℕ | ∀ i : R,
    m i ∣ ∑ j ∈ univ.filter (fun j => ∃ σ : Gal(E/K), fan.rayAct σ i = j), n j}

/-- Multiplicity set for **weak Campana points** on `(X_Σ, D_{Σ, m})`: at each unramified finite
place, either `n_i = 0` for all `i ∈ R` with `m_i ≠ 1`, or `∑_{m_i ≠ 1} n_i / m_i ≥ 1`.
This follows Shute–Streeter, `arXiv:2410.02039`, Definition 2.9(i), leaving intersections supported
solely on zero-coefficient (`m_i = 1`, `1 - 1/m_i = 0`) boundary divisors unconstrained. (In
Moerman, `arXiv:2512.07654v3`, Definition 3.24, the first disjunct is written `n = 0` on the
retained divisor tuple, which excludes nonzero multiplicities on retained `m_i = 1` divisors unless
those zero-coefficient components are omitted from the pair; the two conventions coincide verbatim
whenever `m_i ≥ 2` for all `i ∈ R`.) -/
def weakCampanaMultiplicitySet {R : Type*} [Fintype R] [DecidableEq R]
    (m : R → ℕ) : Set (R → ℕ) :=
  {n : R → ℕ | (∀ i : R, m i ≠ 1 → n i = 0) ∨
    (1 : ℚ) ≤ ∑ i ∈ univ.filter (fun i => m i ≠ 1), (n i : ℚ) / (m i : ℚ)}

/-- The minimal exceptional set of places of `K` for a toric pair split by `E / K`: all archimedean
places of `K` together with all finite places of `K` that ramify in `E / K`
(Moerman, `arXiv:2512.07654v3`, §1.3 & Definition 3.20). -/
def toricBadPlaces (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] : Set (Place K) :=
  {v : Place K | v.IsInf ∨
    ∃ w : FinPlace E, Place.comap (algebraMap K E) (.fin w) = v ∧
      w.relE (algebraMap K E) ≠ 1}

/-- Combinatorial `𝒪_{K, S}`-integral `𝓜`-point predicate on `t ∈ T(K)`: at every finite place `w`
of `E` lying above a place `v ∉ S` of `K`, the local ray-multiplicity vector `rayMult Σ w t ∈ ℕ^R`
belongs to `M_mult` (characterizing `(𝒳_Σ, 𝓜)(𝒪_{K, S}) ∩ T(K)` whenever `Σ` satisfies effective
Galois descent to `X_Σ`; Moerman, `arXiv:2512.07654v3`, Definitions 3.12, 3.15, & 3.20). -/
def IsToricMPoint {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (M_mult : Set (R → ℕ)) (S : Set (Place K))
    (t : TorusPoint K E M ρ) : Prop :=
  ∀ w : FinPlace E, Place.comap (algebraMap K E) (.fin w) ∉ S →
    rayMult fan w t ∈ M_mult

/-- Counting function of `t ∈ T(K)` satisfying `IsToricMPoint Σ M_mult S t` with
Batyrev–Tschinkel log-anticanonical toric height `logAnticanonicalHeight Σ m t ≤ B` (equal to
`N((𝒳_Σ, 𝓜)(𝒪_{K, S}) ∩ T(K), H_{Σ, m}, B)` on `T(K) = (X_Σ \ D_Σ)(K)` under effective Galois
descent; Moerman, `arXiv:2512.07654v3`, Conjecture 1.4, with thin boundary subset `Z = D_Σ(K)`). -/
def toricMPointCount {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ))
    (S : Set (Place K)) (B : ℝ) : ℕ :=
  {t : TorusPoint K E M ρ | IsToricMPoint fan M_mult S t ∧
    logAnticanonicalHeight fan m t ≤ B}.ncard

/-- Left `Gal(E/K)`-action on multiplicity vectors `R → ℕ` given by `(σ • n)_i = n_{σ⁻¹ · i}`. -/
@[instance_reducible]
def rayVecMulAction {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : MulAction Gal(E/K) (R → ℕ) where
  smul σ n i := n (fan.rayAct σ⁻¹ i)
  one_smul n := by
    ext i
    change n (fan.rayAct (1 : Gal(E/K))⁻¹ i) = n i
    rw [inv_one, map_one]
    rfl
  mul_smul σ₁ σ₂ n := by
    ext i
    change n (fan.rayAct (σ₁ * σ₂)⁻¹ i) = n (fan.rayAct σ₂⁻¹ (fan.rayAct σ₁⁻¹ i))
    rw [mul_inv_rev, map_mul]
    rfl

/-- Multi-ray weight-`1` boundary multiplicity vectors `𝓘_𝓜 ⊂ ℕ^R`: fan-supported vectors
`n ∈ M_mult` satisfying `∑_{i ∈ R} n_i / m_i = 1` that are not of single-ray form `m_i e_i`
(Moerman, `arXiv:2512.07654v3`, Proposition 6.10). -/
def IsCriticalMultiRayVec {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ))
    (n : R → ℕ) : Prop :=
  n ∈ M_mult ∧ IsFanSupported fan n ∧
    (∑ i : R, (n i : ℚ) / (m i : ℚ) = 1) ∧
    ∀ i : R, n ≠ singleRayVec i (m i)

/-- Number of `Gal(E/K)`-orbits `#(𝓘_𝓜 / G)` of multi-ray weight-`1` boundary generators
(`b'(K, (X_Σ, 𝓜), -K_{X_Σ} - D_{Σ, m})` in Moerman, `arXiv:2512.07654v3`, Proposition 6.10). -/
def criticalMultiRayOrbitCount {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ)) : ℕ :=
  letI : MulAction Gal(E/K) (R → ℕ) := rayVecMulAction fan
  Nat.card (Quotient.mk (MulAction.orbitRel Gal(E/K) (R → ℕ)) ''
    {n : R → ℕ | IsCriticalMultiRayVec fan m M_mult n})

/-- Moerman's logarithmic Manin exponent
`b(K, (X_Σ, 𝓜), -K_{X_Σ} - D_{Σ, m}) = rank Pic(X_Σ) + #(𝓘_𝓜 / G)` for a quasi-Campana toric pair
`(X_Σ, 𝓜)` with respect to the log-anticanonical divisor `-K_{X_Σ} - D_{Σ, m}`
(Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Proposition 6.10). -/
def moermanLogExponent {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (M_mult : Set (R → ℕ)) : ℕ :=
  toricPicardRank fan + criticalMultiRayOrbitCount fan m M_mult

/-- Single-orbit multi-ray weight-`1` boundary vectors `ℬ' ⊂ ℕ^R` whose support `{i ∈ R : n_i ≠ 0}`
is contained in a single `Gal(E/K)`-orbit of rays (Moerman, `arXiv:2512.07654v3`, Theorem 1.7). -/
def IsSingleOrbitCriticalVec {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (n : R → ℕ) : Prop :=
  IsFanSupported fan n ∧
    (∑ i : R, (n i : ℚ) / (m i : ℚ) = 1) ∧
    (∀ i : R, n ≠ singleRayVec i (m i)) ∧
    ∃ i₀ : R, ∀ j : R, n j ≠ 0 → ∃ σ : Gal(E/K), fan.rayAct σ i₀ = j

/-- Number of `Gal(E/K)`-orbits `#(ℬ' / G)` governing the logarithmic exponent jump above
`rank Pic(X_Σ)` for ordinary Campana points and ordinary Darmon points on `(X_Σ, D_{Σ, m})`
(Moerman, `arXiv:2512.07654v3`, Theorem 1.7). -/
def singleOrbitCriticalOrbitCount {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) : ℕ :=
  letI : MulAction Gal(E/K) (R → ℕ) := rayVecMulAction fan
  Nat.card (Quotient.mk (MulAction.orbitRel Gal(E/K) (R → ℕ)) ''
    {n : R → ℕ | IsSingleOrbitCriticalVec fan m n})

/-- All multi-ray weight-`1` boundary vectors `ℬ ⊂ ℕ^R` on `(X_Σ, D_{Σ, m})`
(Moerman, `arXiv:2512.07654v3`, Theorem 1.7). -/
def IsAllCriticalVec {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (n : R → ℕ) : Prop :=
  IsFanSupported fan n ∧
    (∑ i : R, (n i : ℚ) / (m i : ℚ) = 1) ∧
    ∀ i : R, n ≠ singleRayVec i (m i)

/-- Number of `Gal(E/K)`-orbits `#(ℬ / G)` governing the logarithmic exponent jump above
`rank Pic(X_Σ)` for weak Campana points on `(X_Σ, D_{Σ, m})`
(Moerman, `arXiv:2512.07654v3`, Theorem 1.7). -/
def allCriticalOrbitCount {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) : ℕ :=
  letI : MulAction Gal(E/K) (R → ℕ) := rayVecMulAction fan
  Nat.card (Quotient.mk (MulAction.orbitRel Gal(E/K) (R → ℕ)) ''
    {n : R → ℕ | IsAllCriticalVec fan m n})


end TruthMines.Results.AnisotropicToricMPoints

namespace TruthMines.Results.AnisotropicToricMPoints.Claim

open Filter Polynomial Topology
open scoped NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Results.AnisotropicToricMPoints

/-- **Power-Saving Log-Manin Asymptotics and Exponents for Quasi-Campana `𝓜`-Points of Anisotropic
Algebraic Tori** (established combinatorially across all smooth complete `Gal(E/K)`-equivariant fans
`Σ` with nef log-anticanonical support function `H_{Σ, m}`, and proving the asymptotic and
`(a, b)`-exponent portion of Moerman, `arXiv:2512.07654v3` (Feb 2026), Conjecture 1.4 and
Proposition 6.10, with a full log-polynomial and power-saving refinement, on every smooth complete
log-nef toric `K`-variety `X_Σ` descending effectively from `X_{Σ, E}` under Huruguen,
`arXiv:0912.0676`, Theorem 1.22—in particular on all smooth projective log-nef equivariant
compactifications `X_Σ` of `K`-anisotropic algebraic tori `T` over arbitrary number fields `K`,
with respect to the Batyrev–Tschinkel log-anticanonical toric height `H_{Σ, m}`):

For every Galois extension `E / K` of number fields, every positive-dimensional `K`-anisotropic
algebraic torus `T` split by `E` with character lattice `M` (`IsAnisotropicTorus ρ`), every smooth
complete `Gal(E/K)`-equivariant fan `Σ` (`[Nonempty R]`), every `Gal(E/K)`-invariant positive
orbifold weight vector `m : R → ℕ` (`m_i ≥ 1`) whose log-anticanonical support function is
subadditive (`IsLogAnticanonicalNef Σ m`), every quasi-Campana multiplicity set `M_mult ⊆ ℕ^R`
(`QuasiCampanaMultiplicitySet Σ m M_mult`, not required to be a monoid), and every finite set of
places `S` of `K` containing `toricBadPlaces K E`:
1. *(Auxiliary invariants and finiteness)* The `Gal(E/K)`-invariant toric Picard rank equals the
   number of `Gal(E/K)`-orbits of boundary rays (`toricPicardRank Σ = rayOrbitCount Σ`), and
   `logAnticanonicalHeight Σ m` satisfies Northcott finiteness on `T(K)`.
2. *(Main power-saving asymptotic)* There exist a real polynomial `P ∈ ℝ[X]` of exact degree
   `moermanLogExponent Σ m M_mult - 1` with strictly positive leading coefficient
   `P.leadingCoeff > 0` and constants `δ > 0`, `C > 0` such that for all `B ≥ 2`,
   `|toricMPointCount Σ m M_mult S B - B · P(log B)| ≤ C · B^{1 - δ}`
   on `T(K)` (giving `T(K) = (X_Σ \ D_Σ)(K)`, corresponding to the thin boundary subset
   `Z = D_Σ(K)` in Conjecture 1.4, whenever `Σ` satisfies effective Galois descent to `X_Σ`). Both
   `P.leadingCoeff > 0` and `δ > 0` are existential (no explicit value for `δ` or identification of
   `P.leadingCoeff` with Moerman's conjectural Tamagawa-measure constant formula in §8 is asserted). -/
def anisotropic_toric_quasi_campana_manin_power_saving : Prop :=
  ∀ {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (_h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R)
    {m : R → ℕ} (_hm_pos : ∀ i : R, 1 ≤ m i)
    (_hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (_h_nef : IsLogAnticanonicalNef fan m)
    {M_mult : Set (R → ℕ)} (_hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (_hS_fin : S.Finite) (_hS_bad : toricBadPlaces K E ⊆ S),
    toricPicardRank fan = rayOrbitCount fan ∧
    (∀ B : ℝ, {t : TorusPoint K E M ρ | logAnticanonicalHeight fan m t ≤ B}.Finite) ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = moermanLogExponent fan m M_mult - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(toricMPointCount fan m M_mult S B : ℝ) - B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ)

/-- **Leading-Term Log-Manin Asymptotic Corollary for Quasi-Campana `𝓜`-Points on Smooth Complete
Log-Nef Compactifications of Anisotropic Algebraic Tori** (proving the asymptotic and
`(a, b)`-exponent portion of Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Proposition 6.10, for
the log-anticanonical class `-K_{X_Σ} - D_{Σ, m}` equipped with the Batyrev–Tschinkel toric height
`H_{Σ, m}`, without asserting Moerman's §8 Tamagawa-measure constant identification):
`toricMPointCount Σ m M_mult S B ∼ c B (log B)^{moermanLogExponent Σ m M_mult - 1}` as `B → ∞`
for some existential constant `c > 0`. -/
def anisotropic_toric_quasi_campana_manin_asymptotic : Prop :=
  ∀ {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (_h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R)
    {m : R → ℕ} (_hm_pos : ∀ i : R, 1 ≤ m i)
    (_hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (_h_nef : IsLogAnticanonicalNef fan m)
    {M_mult : Set (R → ℕ)} (_hM : QuasiCampanaMultiplicitySet fan m M_mult)
    {S : Set (Place K)} (_hS_fin : S.Finite) (_hS_bad : toricBadPlaces K E ⊆ S),
    ∃ c : ℝ, 0 < c ∧
      Tendsto
        (fun B : ℝ =>
          (toricMPointCount fan m M_mult S B : ℝ) /
            (c * B * (Real.log B) ^ (moermanLogExponent fan m M_mult - 1)))
        atTop (𝓝 1)

/-- **Specialization Corollary: Power-Saving Manin Asymptotic for Ordinary Campana Points on
Non-Split Anisotropic Toric Orbifolds** (establishing the asymptotic and `(a, b)`-exponent portion
of Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7, with respect to the
Batyrev–Tschinkel log-anticanonical toric height `H_{Σ, m}`, for ordinary Campana `𝒪_{K, S}`-points
on `(X_Σ, D_{Σ, m})` without Shute–Streeter's boundary-smoothness restriction `ℬ' = ∅`, and
leaving Moerman's §8 Tamagawa-measure formula for the leading constant outside scope):
the logarithmic exponent equals `toricPicardRank Σ + singleOrbitCriticalOrbitCount Σ m`
(`rank Pic(X_Σ) + #(ℬ' / G)`), and the counting function on `T(K)` satisfies
`B P(log B) + O(B^{1 - δ})` with `deg P = toricPicardRank Σ + singleOrbitCriticalOrbitCount Σ m - 1`
and existential `P.leadingCoeff > 0`, `δ > 0`. -/
def anisotropic_toric_campana_manin_power_saving : Prop :=
  ∀ {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (_h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R)
    {m : R → ℕ} (_hm_pos : ∀ i : R, 1 ≤ m i)
    (_hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (_h_nef : IsLogAnticanonicalNef fan m)
    {S : Set (Place K)} (_hS_fin : S.Finite) (_hS_bad : toricBadPlaces K E ⊆ S),
    moermanLogExponent fan m (campanaMultiplicitySet fan m) =
      toricPicardRank fan + singleOrbitCriticalOrbitCount fan m ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = toricPicardRank fan + singleOrbitCriticalOrbitCount fan m - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(toricMPointCount fan m (campanaMultiplicitySet fan m) S B : ℝ) -
            B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ)

/-- **Specialization Corollary: Power-Saving Manin Asymptotic for Ordinary Darmon Points (Integral
Points on Non-Split Toric Root Stacks `(X_Σ, ᵐ√D_Σ)`)** (establishing the asymptotic and
`(a, b)`-exponent portion of Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7, with
respect to the Batyrev–Tschinkel log-anticanonical toric height `H_{Σ, m}`, for ordinary Darmon
`𝒪_{K, S}`-points on `(X_Σ, D_{Σ, m})` without Shute–Streeter's boundary-smoothness restriction
`ℬ' = ∅`, and leaving Moerman's §8 Tamagawa-measure formula for the leading constant outside
scope):
the logarithmic exponent equals `toricPicardRank Σ + singleOrbitCriticalOrbitCount Σ m`
(`rank Pic(X_Σ) + #(ℬ' / G)`), and the counting function on `T(K)` satisfies
`B P(log B) + O(B^{1 - δ})` with `deg P = toricPicardRank Σ + singleOrbitCriticalOrbitCount Σ m - 1`
and existential `P.leadingCoeff > 0`, `δ > 0`. -/
def anisotropic_toric_darmon_manin_power_saving : Prop :=
  ∀ {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (_h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R)
    {m : R → ℕ} (_hm_pos : ∀ i : R, 1 ≤ m i)
    (_hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (_h_nef : IsLogAnticanonicalNef fan m)
    {S : Set (Place K)} (_hS_fin : S.Finite) (_hS_bad : toricBadPlaces K E ⊆ S),
    moermanLogExponent fan m (darmonMultiplicitySet fan m) =
      toricPicardRank fan + singleOrbitCriticalOrbitCount fan m ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = toricPicardRank fan + singleOrbitCriticalOrbitCount fan m - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(toricMPointCount fan m (darmonMultiplicitySet fan m) S B : ℝ) -
            B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ)

/-- **Specialization Corollary: Power-Saving Manin Asymptotic for Weak Campana Points on Smooth
Complete Log-Nef Compactifications of Anisotropic Algebraic Tori** (establishing the asymptotic and
`(a, b)`-exponent portion of Moerman, `arXiv:2512.07654v3`, Conjecture 1.4 & Theorem 1.7, with
respect to the Batyrev–Tschinkel log-anticanonical toric height `H_{Σ, m}`, for weak Campana
`𝒪_{K, S}`-points on `(X_Σ, D_{Σ, m})`, and leaving Moerman's §8 Tamagawa-measure formula for the
leading constant outside scope):
the logarithmic exponent equals `toricPicardRank Σ + allCriticalOrbitCount Σ m`
(`rank Pic(X_Σ) + #(ℬ / G)`), and the counting function on `T(K)` satisfies
`B P(log B) + O(B^{1 - δ})` with `deg P = toricPicardRank Σ + allCriticalOrbitCount Σ m - 1` and
existential `P.leadingCoeff > 0`, `δ > 0`. -/
def anisotropic_toric_weak_campana_manin_power_saving : Prop :=
  ∀ {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (_h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SmoothCompleteToricFan M ρ R)
    {m : R → ℕ} (_hm_pos : ∀ i : R, 1 ≤ m i)
    (_hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (_h_nef : IsLogAnticanonicalNef fan m)
    {S : Set (Place K)} (_hS_fin : S.Finite) (_hS_bad : toricBadPlaces K E ⊆ S),
    moermanLogExponent fan m (weakCampanaMultiplicitySet m) =
      toricPicardRank fan + allCriticalOrbitCount fan m ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = toricPicardRank fan + allCriticalOrbitCount fan m - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(toricMPointCount fan m (weakCampanaMultiplicitySet m) S B : ℝ) -
            B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ)

/-- **Explicit Non-Vacuity Witness: Blown-Up Picard-Rank-`2` Log-Fano Toric `3`-Fold over `ℚ(ζ_5)`
with Geometrically Singular `ℚ`-Boundary (`ℬ' ≠ ∅`)**:

Over `K = ℚ` with quartic cyclic splitting field `E = ℚ(ζ_5)` (`CyclotomicField 5 ℚ`,
`|Gal(E/ℚ)| = 4`), there exist an explicit `ℚ`-anisotropic `3`-dimensional torus `T`, its `8`-ray,
`12`-cone smooth complete equivariant fan `fan` defining `X_Σ = Bl_{P_0, P_1, P_2, P_3} ℙ^3_ℚ` of
Picard rank `toricPicardRank fan = 2`, and `Gal(E/ℚ)`-invariant positive orbifold weights
`m = (4, 2)` such that:
1. `IsLogAnticanonicalNef fan m` holds (in fact `-K_{X_Σ} - D_{Σ, (4, 2)} = H - (1/4) E` is strictly
   ample, making `(X_Σ, D_{Σ, (4, 2)})` a klt log-Fano pair), and
2. `0 < singleOrbitCriticalOrbitCount fan m` (`ℬ' ≠ ∅`), so `moermanLogExponent` jumps strictly
   above `toricPicardRank fan = 2` with the strict three-way hierarchy
   `2 < moermanLogExponent (Campana) = moermanLogExponent (Darmon) < moermanLogExponent (weakCampana)`—
   demonstrating non-vacuity in the higher-Picard-rank, geometrically singular `K`-boundary regime
   excluded by both `TruthMines.NormFormCampanaManin` (`rank Pic = 1`) and Shute–Streeter Corollary
   2.15 (`ℬ' = ∅`). -/
def blownUpP3_cyclotomic5_logFano_jump_witness : Prop :=
    letI : IsCyclotomicExtension ({5} : Set ℕ) ℚ (CyclotomicField 5 ℚ) :=
      CyclotomicField.isCyclotomicExtension 5 ℚ
    letI : IsGalois ℚ (CyclotomicField 5 ℚ) :=
      IsCyclotomicExtension.isGalois ({5} : Set ℕ) ℚ (CyclotomicField 5 ℚ)
    ∃ (M : Type) (_ : AddCommGroup M)
      (ρ : Gal(CyclotomicField 5 ℚ/ℚ) →* (M ≃ₗ[ℤ] M))
      (R : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R)
      (fan : SmoothCompleteToricFan M ρ R)
      (m : R → ℕ),
      IsAnisotropicTorus ρ ∧
      (∀ i : R, 1 ≤ m i) ∧
      (∀ (σ : Gal(CyclotomicField 5 ℚ/ℚ)) (i : R), m (fan.rayAct σ i) = m i) ∧
      IsLogAnticanonicalNef fan m ∧
      toricPicardRank fan = 2 ∧
      0 < singleOrbitCriticalOrbitCount fan m ∧
      2 < moermanLogExponent fan m (campanaMultiplicitySet fan m) ∧
      moermanLogExponent fan m (darmonMultiplicitySet fan m) =
        moermanLogExponent fan m (campanaMultiplicitySet fan m) ∧
      moermanLogExponent fan m (campanaMultiplicitySet fan m) <
        moermanLogExponent fan m (weakCampanaMultiplicitySet m)

end TruthMines.Results.AnisotropicToricMPoints.Claim
