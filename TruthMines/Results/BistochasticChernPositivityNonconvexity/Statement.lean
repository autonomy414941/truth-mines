/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.InformationTheory.Quantum.ChoiKraus
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Nonconvexity of the Bistochastic Slice of Hereditary Top-Chern Determinant Positivity

In Griffiths' problem on characteristic forms of Griffiths-positive Hermitian holomorphic vector
bundles (P. A. Griffiths, *Hermitian differential geometry, Chern classes, and positive vector
bundles*, in *Global Analysis (Papers in Honor of K. Kodaira)*, Univ. Tokyo Press, 1969, 185–251),
pointwise weak nonnegativity of the top Chern form `c_n(E, h)` at a point reduces via Finski's
curvature-operator dictionary (S. Finski, *J. Lond. Math. Soc.* (2) **106**(2) (2022), 1539–1579)
to nonnegativity of the determinant differential invariant

`Γ_n(H) = det(∂_X) det H(X)`

for positive complex-linear maps `H : M_n(ℂ) → M_n(ℂ)`. While `Γ_n(H) ≥ 0` holds for `n ≤ 3`
(S. Finski 2022 for `n = 2`; X. Wan, `arXiv:2601.10424v2` (2026) for `n = 3`) and for all
decomposable maps `H ∈ CP_n + coCP_n` (S. Sra, `hexagon:2610.00728v1` (2026), Theorem 2.3),
Y.-H. Du (`arXiv:2610.05931v1` (2026)) constructed positive maps in rank `n ≥ 9` with `Γ_n < 0`,
and D. Z. Liu (`zenodo:23607592` (2026)) compressed Du's construction to rank `n ≥ 8`.

Suvrit Sra ([*Weak positivity of Schur forms under decomposable curvature*, `hexagon:2610.00728v1`
(October 2026)](https://hexagonmath.org/2610.00728v1), eq. (1.3)) introduced the hereditary
determinant-positivity class

`K_n = { H : M_n(ℂ) → M_n(ℂ) positive : Γ_k(H_{V, U}) ≥ 0 for all 1 ≤ k ≤ n and isometries V, U }`

where `H_{V, U}(Y) = Uᴴ H(V Y Vᴴ) U`, proved that `H ∈ K_n` if and only if `Γ_n(H + S) ≥ 0` for
every entanglement-breaking map `S` (Theorem 3.2), and proved that `K_n` (as well as its interior
and its trace-normalized slice `{H ∈ K_n : Tr H(I_n) = n}`) is nonconvex for `n ≥ 9` (Theorem 4.4
and Corollary 4.5). Because the four summands in Theorem 4.4 have a bistochastic average `H_9`
(`H_9(I_9) = H_9*(I_9) = I_9`) without being individually bistochastic, Sra posed as an open
problem (§1.2, p. 4 and §6.3, p. 24):

* **Open Problem 2 (`hexagon:2610.00728v1`, §1.2 p. 4 and §6.3 p. 24)**: convexity of the
  bistochastic slice `{ H ∈ K_n : H(I_n) = H*(I_n) = I_n }` of hereditary determinant positivity.

This module specifies two theorems resolving Open Problem 2 in the negative and lowering the
rank threshold for nonconvexity of `K_n` (and its strict interior and trace-normalized slice) from
`n ≥ 9` down to `n ≥ 8`:

1. **`Claim.bistochastic_slice_nonconvex`**: For every `n ≥ 32`, there exist four strictly positive
   bistochastic linear maps `T_0, T_1, T_2, T_3 : M_n(ℂ) → M_n(ℂ)` lying in the strict uniform
   hereditary determinant-positivity class (and in `K_n`) together with positive convex weights
   `w_0 + w_1 + w_2 + w_3 = 1` whose strictly positive bistochastic convex combination `Tbar`
   satisfies `Γ_n(Tbar) < 0` (and thus `Tbar ∉ K_n`).
2. **`Claim.hereditary_det_pos_nonconvex_from_eight`**: For every `n ≥ 8`, there exist four
   strictly positive linear maps `G_0, G_1, G_2, G_3 : M_n(ℂ) → M_n(ℂ)` in the strict uniform
   hereditary determinant-positivity class (and in `K_n`), each satisfying the common trace
   normalization `Tr(G_i(I_n)) = n`, together with positive convex weights `w_0 + w_1 + w_2 + w_3 = 1`
   whose strictly positive convex combination `Gbar` satisfies `Γ_n(Gbar) < 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BistochasticChernPositivityNonconvexity

open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.InformationTheory.Quantum

noncomputable section

/-- The `n × n` complex matrix algebra `M_n(ℂ)`. -/
abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

/-- The space of `ℂ`-linear superoperators `M_n(ℂ) →ₗ[ℂ] M_n(ℂ)`. -/
abbrev Superop (n : ℕ) : Type := Mat n →ₗ[ℂ] Mat n

/-- The top-Chern determinant differential invariant `Γ_n(H) = det(∂_X) det H(X)` of a complex-linear
map `H : M_n(ℂ) → M_n(ℂ)` (`hexagon:2610.00728v1`, eq. (1.2), p. 2; `arXiv:2610.05931v1`, eq. (2.7);
`zenodo:23607592`, eq. (1)), expanded via Leibniz's determinant formula on both output rows/columns
and input partial derivatives (`Γ_n(Id_n) = n!`). -/
def gammaInvariant {n : ℕ} (H : Superop n) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n), ∑ η : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
      ((Equiv.Perm.sign η : ℤ) : ℂ) *
      ∏ a : Fin n, H (Matrix.single (ρ a) (η a) (1 : ℂ)) a (σ a)

/-- An `n × k` complex matrix `V` is an isometry (`V : ℂ^k → ℂ^n` isometric) if `Vᴴ * V = I_k`. -/
def IsIsometryMatrix {n k : ℕ} (V : Matrix (Fin n) (Fin k) ℂ) : Prop :=
  Vᴴ * V = 1

/-- The square compression `H_{V, U} : M_k(ℂ) → M_k(ℂ)` given by `Y ↦ Uᴴ H(V Y Vᴴ) U` for
`n × k` matrices `V, U` (`hexagon:2610.00728v1`, §1, p. 3, eq. (1.3)). -/
def squareCompression {n k : ℕ} (H : Superop n)
    (V U : Matrix (Fin n) (Fin k) ℂ) : Superop k where
  toFun Y := Uᴴ * H (V * Y * Vᴴ) * U
  map_add' Y₁ Y₂ := by
    simp [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c Y := by
    simp [Matrix.mul_smul, Matrix.smul_mul, map_smul]

/-- The hereditary determinant-positivity class `K_n` (`hexagon:2610.00728v1`, eq. (1.3), p. 3):
`H : M_n(ℂ) → M_n(ℂ)` is a positive linear map (`X ⪰ 0 ⟹ H(X) ⪰ 0`) such that every square
compression `H_{V, U}` in every size `1 ≤ k ≤ n` along independent isometries `V, U : ℂ^k → ℂ^n`
has real nonnegative determinant invariant `Γ_k(H_{V, U}) ≥ 0`. -/
def InHereditaryDetPosClass (n : ℕ) (H : Superop n) : Prop :=
  IsPositiveMap H ∧
  ∀ (k : ℕ), 1 ≤ k → k ≤ n →
    ∀ (V U : Matrix (Fin n) (Fin k) ℂ),
      IsIsometryMatrix V → IsIsometryMatrix U →
        (gammaInvariant (squareCompression H V U)).im = 0 ∧
        0 ≤ (gammaInvariant (squareCompression H V U)).re

/-- A complex-linear map `H : M_n(ℂ) → M_n(ℂ)` is strictly positive (`arXiv:2610.05931v1`, §2;
`zenodo:23607592`, §1; `hexagon:2610.00728v1`, §2.2) if it maps every nonzero positive-semidefinite
matrix to a strictly positive-definite matrix. -/
def IsStrictlyPositiveMap {n : ℕ} (H : Superop n) : Prop :=
  ∀ ⦃X : Mat n⦄, X.PosSemidef → X ≠ 0 → (H X).PosDef

/-- Strict uniform hereditary determinant positivity (`hexagon:2610.00728v1`, Corollary 4.5, p. 18,
characterizing strictly positive maps in the interior of `K_n` relative to Hermiticity-preserving
maps): `H` is strictly positive and there exists `δ > 0` such that `Γ_k(H_{V, U}) ≥ δ` for every
`1 ≤ k ≤ n` and every pair of isometries `V, U : ℂ^k → ℂ^n`. -/
def InStrictHereditaryDetPosClass (n : ℕ) (H : Superop n) : Prop :=
  IsStrictlyPositiveMap H ∧
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (k : ℕ), 1 ≤ k → k ≤ n →
      ∀ (V U : Matrix (Fin n) (Fin k) ℂ),
        IsIsometryMatrix V → IsIsometryMatrix U →
          (gammaInvariant (squareCompression H V U)).im = 0 ∧
          δ ≤ (gammaInvariant (squareCompression H V U)).re

/-- A linear map `H : M_n(ℂ) → M_n(ℂ)` is unital if `H(I_n) = I_n`. -/
def IsUnitalMap {n : ℕ} (H : Superop n) : Prop :=
  H 1 = 1

/-- A linear map `H : M_n(ℂ) → M_n(ℂ)` is bistochastic (`hexagon:2610.00728v1`, §1 p. 2 and §2.2
p. 8) if it is both unital (`H(I_n) = I_n`) and trace-preserving (`Tr(H(X)) = Tr(X)` for all `X`,
equivalently `H*(I_n) = I_n` under the Hilbert–Schmidt inner product). -/
def IsBistochasticMap {n : ℕ} (H : Superop n) : Prop :=
  IsUnitalMap H ∧ IsTracePreserving H

/-- **Negative Resolution of Sra's Open Problem on the Bistochastic Slice of `K_n`
(`hexagon:2610.00728v1`, §1.2 p. 4 and §6.3 p. 24)**:
For every dimension `n ≥ 32`, the bistochastic slice `{ H ∈ K_n : H(I_n) = H*(I_n) = I_n }` of
hereditary determinant positivity (as well as its strict uniform interior) fails to be convex:
there exist four strictly positive, individually bistochastic linear maps
`T_0, T_1, T_2, T_3 : M_n(ℂ) → M_n(ℂ)` belonging to `K_n` and `InStrictHereditaryDetPosClass n`,
and positive real weights `w_0, w_1, w_2, w_3 > 0` summing to `1`, whose convex combination
`Tbar = ∑_{i=0}^3 w_i T_i` is strictly positive and bistochastic yet satisfies `Γ_n(Tbar) < 0`
(and therefore `Tbar ∉ K_n`). -/
def Claim.bistochastic_slice_nonconvex : Prop :=
  ∀ n : ℕ, 32 ≤ n →
    ∃ (T : Fin 4 → Superop n) (w : Fin 4 → ℝ),
      (∀ i : Fin 4, 0 < w i) ∧
      (∑ i : Fin 4, w i) = 1 ∧
      (∀ i : Fin 4,
        InHereditaryDetPosClass n (T i) ∧
        InStrictHereditaryDetPosClass n (T i) ∧
        IsBistochasticMap (T i)) ∧
      let Tbar : Superop n := ∑ i : Fin 4, (w i : ℂ) • T i
      IsStrictlyPositiveMap Tbar ∧
      IsBistochasticMap Tbar ∧
      (gammaInvariant Tbar).im = 0 ∧
      (gammaInvariant Tbar).re < 0 ∧
      ¬ InHereditaryDetPosClass n Tbar

/-- **Rank-Eight Nonconvexity of Hereditary Determinant Positivity `K_n` and Its Strict Interior
and Trace-Normalized Slice** (sharpening S. Sra, `hexagon:2610.00728v1`, Theorem 4.4 and
Corollary 4.5, pp. 17–18 from `n ≥ 9` down to `n ≥ 8` via D. Z. Liu's rank-eight compression,
`zenodo:23607592`, Proposition 2.1 and Theorem 2.2):
For every dimension `n ≥ 8`, there exist four strictly positive linear maps
`G_0, G_1, G_2, G_3 : M_n(ℂ) → M_n(ℂ)` belonging to `K_n` and `InStrictHereditaryDetPosClass n`,
each normalized to `Tr(G_i(I_n)) = n`, and positive real weights `w_0, w_1, w_2, w_3 > 0` summing
to `1`, whose strictly positive convex combination `Gbar = ∑_{i=0}^3 w_i G_i` satisfies
`Γ_n(Gbar) < 0` (and therefore `Gbar ∉ K_n`). -/
def Claim.hereditary_det_pos_nonconvex_from_eight : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    ∃ (G : Fin 4 → Superop n) (w : Fin 4 → ℝ),
      (∀ i : Fin 4, 0 < w i) ∧
      (∑ i : Fin 4, w i) = 1 ∧
      (∀ i : Fin 4,
        InHereditaryDetPosClass n (G i) ∧
        InStrictHereditaryDetPosClass n (G i) ∧
        (G i 1).trace = (n : ℂ)) ∧
      let Gbar : Superop n := ∑ i : Fin 4, (w i : ℂ) • G i
      IsStrictlyPositiveMap Gbar ∧
      (gammaInvariant Gbar).im = 0 ∧
      (gammaInvariant Gbar).re < 0 ∧
      ¬ InHereditaryDetPosClass n Gbar

end

end TruthMines.Results.BistochasticChernPositivityNonconvexity
