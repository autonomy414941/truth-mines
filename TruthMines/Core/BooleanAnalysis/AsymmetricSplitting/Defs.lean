-- SPDX-License-Identifier: Apache-2.0
-- Adapted from google-research/symmetric-q-stability-lean (commit d891d0d792fc) for TruthMines.Core.
-- Copyright (c) 2026 Google LLC. Released under Apache 2.0 license (see TruthMines/Core/LICENSE-APACHE).
-- Modified for Truth Mines under mathematical subject namespace TruthMines.Core.BooleanAnalysis for Lean and Mathlib v4.35.0.
module

public import TruthMines.Core.BooleanAnalysis.ActiveCoordinates
public import TruthMines.Core.BooleanAnalysis.HalfStability
public import TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairExpr

@[expose] public section

/-!
# Section 9 of (M): definitions (stage B, `13/25 ≤ |ρ| ≤ R_old`)

Definitions for the dimension induction of (M) Section 9 (arXiv:2612.11578, l. 2135-3263)
with the cells of (C) Proposition `induction` (arXiv:2612.11578, l. 440-488: cell 0
starts at `r = 1.1139`). The cell data are those of arXiv:2612.11578 (`ROWS`, `COEFS`), which are
authoritative; `COEFS` agree with (M) Table 3 (l. 3231-3263) and `ROWS` with (M) Table 2 (l. 2351-2376) except
`r₀` of cell 0.

Notation local to Section 9 lives in the namespace `TruthMines.Core.BooleanAnalysis.AsymmetricSplitting`.

* `psi = D - 1` ((M) l. 2162), the splitting `G` ((M) (9.3)-(9.4), l. 2224-2229), the functions `N, M, R` of
  (M) Lemma 9.2(d) ((9.5)-(9.7), l. 2236-2244);
* correlations: `r = D(ρ)`, `s = √(1-ρ²) = r² - 1`, `δ = (1-ρ)/2`, `ρ = rhoOf r = √(1 - (r²-1)²)` ((M) (9.2));
* the cells (`Cell`, `cell : Fin 10 → Cell`), profiles `Phat`, `Bhat` ((M) (9.9)), the polynomial divided
  differences `A`, `C` ((M) (9.10)-(9.11)), the cap `bcap = b` ((M) (9.8)) and the domain `Ω` ((M) l. 2347);
* the pair quantities `D, S, w` of (M) (9.12) (`pairD`, `pairS`, `pairW`);
* the closure data `V₀, V₁, J₁` of (M) Lemma 9.9 (l. 2950-2956);
* active coordinates, sections, and the seven base functions of (M) Lemma 9.11 (l. 3058-3059).
-/

namespace TruthMines.Core.BooleanAnalysis.AsymmetricSplitting

open Finset TruthMines.Core.BooleanAnalysis

/-! ## The splitting `G` ((M) Sec. 9.2) -/

/-- `L_G = 0.654` ((M) (9.3), l. 2224). -/
def LG : ℚ := 327 / 500

/-- `U_G = -0.24` ((M) (9.3)). -/
def UG : ℚ := -6 / 25

/-- `V_G = 0.113` ((M) (9.3)). -/
def VG : ℚ := 113 / 1000

/-- `g₀ = 2 L_G = 1.308` ((M) (9.3)). -/
def g0 : ℚ := 327 / 250

/-- `ψ(x) = D(x) - 1` ((M) l. 2162). -/
noncomputable def psi (x : ℝ) : ℝ := D x - 1

/-- `λ(h) = L_G + U_G h + V_G h²` ((M) (9.3)). -/
noncomputable def lam (h : ℝ) : ℝ := (LG : ℝ) + (UG : ℝ) * h + (VG : ℝ) * h ^ 2

/-- `h(p) = 2√(p(1-p)) = H(2p - 1)` ((M) l. 2226). -/
noncomputable def hfun (p : ℝ) : ℝ := 2 * Real.sqrt (p * (1 - p))

/-- The asymmetric splitting `G(p) = ψ(2p-1) (2p + hλ(h))/(1 + hλ(h))`, `h = h(p)` ((M) (9.4), l. 2227-2229).
Used for `p ∈ [0, 1]`. -/
noncomputable def G (p : ℝ) : ℝ :=
  psi (2 * p - 1) * ((2 * p + hfun p * lam (hfun p)) / (1 + hfun p * lam (hfun p)))

/-- `c(y) = √(1 - y²)` ((M) Lemma 9.2(d), l. 2236). -/
noncomputable def cy (y : ℝ) : ℝ := Real.sqrt (1 - y ^ 2)

/-- `h = 2yc` ((M) Lemma 9.2(d)). -/
noncomputable def hy (y : ℝ) : ℝ := 2 * y * cy y

/-- `η = (1 + hλ(h))⁻¹` ((M) Lemma 9.2(d)). -/
noncomputable def etay (y : ℝ) : ℝ := 1 / (1 + hy y * lam (hy y))

/-- `a = 1 - y/(1 + c)` ((M) Lemma 9.2(d)). -/
noncomputable def ay (y : ℝ) : ℝ := 1 - y / (1 + cy y)

/-- `N(y) = 2a(y + cλ(h))η` ((M) (9.5), l. 2237). -/
noncomputable def Nfun (y : ℝ) : ℝ := 2 * ay y * (y + cy y * lam (hy y)) * etay y

/-- `M(y) = η[-2 + 2L_G y/(1+c) - 4c²(U_G + 2V_G yc) + 2(y + cλ(h))/(1+c) + 4L_G cλ(h)]`
((M) (9.6), l. 2238-2243). -/
noncomputable def Mfun (y : ℝ) : ℝ :=
  etay y * (-2 + 2 * (LG : ℝ) * y / (1 + cy y) - 4 * cy y ^ 2 * ((UG : ℝ) + 2 * (VG : ℝ) * y * cy y) +
    2 * (y + cy y * lam (hy y)) / (1 + cy y) + 4 * (LG : ℝ) * cy y * lam (hy y))

/-- `R(y) = 2ca(c + yλ(h))η` ((M) (9.7), l. 2244). -/
noncomputable def Rfun (y : ℝ) : ℝ := 2 * cy y * ay y * (cy y + y * lam (hy y)) * etay y

/-! ## Correlation parameters ((M) (9.2), l. 2184-2196) -/

/-- `ρ(r) = √(1 - (r² - 1)²)`, the inverse of `ρ ↦ r = D(ρ)` on `[0, 1]`. -/
noncomputable def rhoOf (r : ℝ) : ℝ := Real.sqrt (1 - (r ^ 2 - 1) ^ 2)

/-! ## The cells ((M) Table 2 with (C) Proposition `induction`) -/

/-- A correlation cell ((M) Sec. 9.4, l. 2313-2321): the `r`-range `[r₀, r₁]`, the parameters `(α, Λ, μ)`, the
dyadic `δ`-range `[d₀, d₁]`, and the profile coefficients `10⁹ c_j` (`j = 1, …, 12`; `coef ⟨j-1, _⟩ = 10⁹ c_j`). -/
structure Cell where
  /-- left end of the `r`-range -/
  r0 : ℚ
  /-- right end of the `r`-range -/
  r1 : ℚ
  /-- `α` -/
  alpha : ℚ
  /-- `Λ` -/
  Lam : ℚ
  /-- `μ` -/
  mu : ℚ
  /-- left end of the `δ`-range -/
  d0 : ℚ
  /-- right end of the `δ`-range -/
  d1 : ℚ
  /-- `coef ⟨j - 1, _⟩ = 10⁹ c_j` for `j = 1, …, 12` -/
  coef : Fin 12 → ℤ

/-- `ρ` belongs to the cell `c`: `0 < ρ < 1` and `r = D(ρ) ∈ [r₀, r₁]` ((M) Prop. 9.6, l. 2425). -/
def InCell (c : Cell) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ (c.r0 : ℝ) ≤ D ρ ∧ D ρ ≤ (c.r1 : ℝ)

/-! ## Profiles and their divided differences ((M) (9.9)-(9.11)) -/

/-- `P̂(m) = 1 + Σ_{j=1}^{12} c_j m^j` ((M) (9.9), l. 2318). -/
noncomputable def Phat (c : Cell) (m : ℝ) : ℝ :=
  1 + ∑ j : Fin 12, ((c.coef j : ℝ) / 10 ^ 9) * m ^ (j.val + 1)

/-- `B̂(m) = (1 - m²) P̂(m)` ((M) (9.9)). -/
noncomputable def Bhat (c : Cell) (m : ℝ) : ℝ := (1 - m ^ 2) * Phat c m

/-- The coefficients of `P̂`: `c₀ = 1`, `c_j = coef(j-1)/10⁹` for `1 ≤ j ≤ 12`, `0` otherwise. -/
def pcoef (c : Cell) (j : ℕ) : ℚ :=
  if j = 0 then 1 else if h : j ≤ 12 then (c.coef ⟨j - 1, by omega⟩ : ℚ) / 10 ^ 9 else 0

/-- The power coefficients `b_k = c_k - c_{k-2}` of `B̂(m) = Σ_{k=0}^{14} b_k m^k`. -/
def bcoef (c : Cell) (k : ℕ) : ℚ :=
  pcoef c k - if 2 ≤ k then pcoef c (k - 2) else 0

/-- `Σ_{k=0}^{n} b_k m^k`. -/
noncomputable def polyEval (b : ℕ → ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), b k * m ^ k

/-- The polynomial `C` of (M) (9.11), l. 2340-2342, for `B̂ = Σ_{k ≤ n} b_k m^k`:
`C = Σ_k b_k Σ_{1 ≤ j ≤ k, j odd} binom(k, j) m^{k-j} x^{j-1}`
(`= (B̂(m+x) - B̂(m-x))/(2x)` for `x ≠ 0`; used also at `x = 0`). -/
noncomputable def ddC (b : ℕ → ℝ) (n : ℕ) (m x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), b k * ∑ j ∈ range (k + 1),
    if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0

/-- The polynomial `A` of (M) (9.11): `A = -Σ_k b_k Σ_{2 ≤ j ≤ k, j even} binom(k, j) m^{k-j} x^{j-2}`
(`= (2B̂(m) - B̂(m+x) - B̂(m-x))/(2x²)` for `x ≠ 0`; used also at `x = 0`). -/
noncomputable def ddA (b : ℕ → ℝ) (n : ℕ) (m x : ℝ) : ℝ :=
  -∑ k ∈ range (n + 1), b k * ∑ j ∈ range (k + 1),
    if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0

/-- `C` for the profile of the cell `c`. -/
noncomputable def Cc (c : Cell) (m x : ℝ) : ℝ := ddC (fun k => (bcoef c k : ℝ)) 14 m x

/-- `A` for the profile of the cell `c`. -/
noncomputable def Ac (c : Cell) (m x : ℝ) : ℝ := ddA (fun k => (bcoef c k : ℝ)) 14 m x

/-! ## Closure data ((M) (9.14) and Lemma 9.9) -/

/-- The left side of (M) (9.14): `A [B̂(m) + (2α - 1) x C + (Λ - 1) x² A]`. -/
noncomputable def closureLHS (c : Cell) (m x : ℝ) : ℝ :=
  Ac c m x * (Bhat c m + (2 * (c.alpha : ℝ) - 1) * x * Cc c m x + ((c.Lam : ℝ) - 1) * x ^ 2 * Ac c m x)

/-- The right side of (M) (9.14): `μ (1 + r)² (1 - ((r - 1)/L_G) C)²`. -/
noncomputable def closureRHS (c : Cell) (r m x : ℝ) : ℝ :=
  (c.mu : ℝ) * (1 + r) ^ 2 * (1 - (r - 1) / (LG : ℝ) * Cc c m x) ^ 2

/-- `V_i = μ(1 + r_i)²(1 - k_i C)² - A[B̂ + (2α - 1)xC + (Λ - 1)x²A]` at `r = r_i` ((M) Lemma 9.9,
l. 2953): `Vend c r m x = closureRHS c r m x - closureLHS c m x`. -/
noncomputable def Vend (c : Cell) (r m x : ℝ) : ℝ := closureRHS c r m x - closureLHS c m x

/-- `J₁ = 1 - k₁ C`, `k₁ = (r₁ - 1)/L_G` ((M) Lemma 9.9, l. 2955). -/
noncomputable def J1 (c : Cell) (m x : ℝ) : ℝ := 1 - ((c.r1 : ℝ) - 1) / (LG : ℝ) * Cc c m x

/-! ## The pair quantities ((M) (9.12), l. 2379-2383) -/

/-- `D = (G(p_δ) + G(p_{1-δ}) - G(p₀) - G(p₁))/2`, `p_t = p₀ + t(p₁ - p₀)`. -/
noncomputable def pairD (δ p0 p1 : ℝ) : ℝ :=
  (G (p0 + δ * (p1 - p0)) + G (p0 + (1 - δ) * (p1 - p0)) - G p0 - G p1) / 2

/-- `S = αG(p₁) + (1 - α)G(p₀)`. -/
noncomputable def pairS (α p0 p1 : ℝ) : ℝ := α * G p1 + (1 - α) * G p0

/-- `w = z - (G(p₁) - G(p₀))/g₀`, `z = p₁ - p₀`. -/
noncomputable def pairW (p0 p1 : ℝ) : ℝ := (p1 - p0) - (G p1 - G p0) / (g0 : ℝ)

/-! ## The base functions of (M) Lemma 9.11 (l. 3058-3059) -/

/-- Binary code of a point of `{-1,1}³` (`-1 ↦ 0`, `1 ↦ 1`, coordinate `k` is bit `k`), as in `induction.py`. -/
def code3 (x : Fin 3 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0)

/-- The positive sets of the seven base functions (`induction.py`, l. 354-356): `{7}`, `{7,6}`, `{7,6,5}`, their
duals `{1,…,7}`, `{2,…,7}`, `{3,…,7}`, and majority `{3,5,6,7}`. -/
def baseSets : Fin 7 → Finset ℕ :=
  ![{7}, {7, 6}, {7, 6, 5}, {1, 2, 3, 4, 5, 6, 7}, {2, 3, 4, 5, 6, 7}, {3, 4, 5, 6, 7}, {3, 5, 6, 7}]

/-- The Boolean function on `{-1,1}³` with positive set `S` (in binary coding). -/
def baseFun (S : Finset ℕ) : (Fin 3 → Bool) → ℝ := fun x => if code3 x ∈ S then 1 else -1

end TruthMines.Core.BooleanAnalysis.AsymmetricSplitting

end
