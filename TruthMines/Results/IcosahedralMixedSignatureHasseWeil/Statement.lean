module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Unconditional Hasse–Weil Entirety, Entire Quotient Factorization, and `s = 1` Analytic-Rank Monotonicity Over Non-Totally-Real Icosahedral (`A₅`) Number Fields

Formal specification (`Claim.nonTotallyRealIcosahedralHasseWeilEntirety`) of global Hasse–Weil
entireness, completed functional equation, entire Artin-twist quotient factorization, and `s = 1`
analytic-rank monotonicity and root-number parity for base changes `W.baseChange F` of arbitrary
rational elliptic curves `W / ℚ` across all subfields `F ⊆ K` of any non-totally-real Galois
`A₅`-extension `K / ℚ` (`Gal(K / ℚ) ≃* A₅`, `K ⊈ ℝ`).

## Mathematical Context and External Scope

* **Strict non-CM, non-solvable, mixed-signature field class**: For any Galois `A₅`-extension
  `K ⊂ ℂ` over `ℚ` with `K ⊈ ℝ`, complex conjugation restricts to a non-trivial involution
  `c_∞ ∈ Gal(K / ℚ) ≃* A₅` (cycle type `(1)(2, 2)`). Since `A₅` is simple, the commutator normal
  closure satisfies `[A₅, c_∞] = A₅`, so every proper intermediate extension `ℚ ⊂ F ⊆ K` is
  non-solvable and strictly non-CM (not embeddable into any totally real or CM field, and
  satisfying `K ∩ R = ℚ` for every Galois totally real or CM extension `R / ℚ`). In particular,
  `F = K^{A₄}` (`[F : ℚ] = 5`, e.g. `ℚ[x] / (x⁵ + 20 x + 16)` with `disc = 32000²` and signature
  `(r₁, r₂) = (1, 2)`) and `F = K^{D₅}` (`[F : ℚ] = 6`, signature `(2, 2)`) form infinite families
  of mixed-signature non-solvable number fields outside solvable base change (Arthur–Clozel 1989;
  Ghosh 2024) and potential-automorphy theorems over totally real or CM fields
  (Boxer–Calegari–Gee–Pilloni 2025; Allen et al. 2023).
* **Complete Hasse–Weil Euler product and Deligne archimedean normalization**:
  `WeierstrassCurve.LSeries` in Mathlib takes the Euler product over **all** maximal ideals
  `p : HeightOneSpectrum (𝓞 F)` of local `p`-minimal Weierstrass Euler factors (including bad and
  wildly ramified primes). Following Deligne (1979, §5.3) and Dokchitser–Evans–Wiersema (2021,
  §2.6, p. 12), each real place contributes `Γ_ℂ(s)` and each complex place contributes `Γ_ℂ(s)²`,
  so `Λ(W / F, s) = Γ_ℂ(s)^{[F : ℚ]} L(W / F, s)` on `{0 < Re(s)}` where
  `Complex.Gammaℂ s = 2 · (2π)^{-s} · Γ(s)`.

## References

* E. Artin, *Über eine neue Art von L-Reihen*, Abh. Math. Sem. Univ. Hamburg **3** (1924), 89–108.
* J. Tate, *On the conjectures of Birch and Swinnerton-Dyer and a geometric analog*, Séminaire
  Bourbaki, Vol. 9 (1965/1966), Exp. No. 306, 415–440.
* P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*, Proc. Sympos. Pure Math. **33**,
  Part 2 (1979), 313–346, §5.3.
* H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J.
  Math. **105** (1983), 367–464.
* D. Ramakrishnan, *Modularity of the Rankin–Selberg L-series, and multiplicity one for SL(2)*,
  Ann. of Math. (2) **152** (2000), 45–111, Theorem M.
* C. Breuil, B. Conrad, F. Diamond, and R. Taylor, *On the modularity of elliptic curves over ℚ:
  wild 3-adic exercises*, J. Amer. Math. Soc. **14** (2001), 843–939.
* H. H. Kim, *Functoriality for the exterior square of GL₄ and the symmetric fourth of GL₂*,
  J. Amer. Math. Soc. **16** (2003), 139–183, Theorem B.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture I, II*, Invent. Math. **178**
  (2009), 485–586.
* M. Kisin, *Modularity of 2-adic Barsotti–Tate representations*, J. Amer. Math. Soc. **22**
  (2009), 641–690.
* G. Henniart, *Correspondance de Langlands et fonctions L des carrés extérieurs et symétriques*,
  Int. Math. Res. Not. **2010**, no. 4, 633–673, Theorems 1.1–1.2.
* V. Dokchitser, R. Evans, and H. Wiersema, *On a BSD-type formula for L-values of Artin twists
  of elliptic curves*, J. Reine Angew. Math. **773** (2021), 199–230, §2.6.
* S. Ghosh, *Minimal subfields of elliptic curves*, Canad. Math. Bull. **67** (2024), 1030–1044.
* V. Dokchitser, *A note on the parity conjecture and base change*, arXiv:2407.18260 (2024),
  Corollary 3.4.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.IcosahedralMixedSignatureHasseWeil

open Complex WeierstrassCurve

/-- `L : ℂ → ℂ` and `Λ : ℂ → ℂ` form a completed entire Hasse–Weil `L`-function for a Weierstrass
curve `E / K` over a number field `K` with global root number `w ∈ {1, -1}` and positive integer
conductor `N`:
* both `L` and `Λ` are entire on `ℂ` (`Differentiable ℂ L` and `Differentiable ℂ Λ`);
* `L` agrees with Mathlib's full global minimal Euler-product Dirichlet series `E.LSeries` on the
  Hasse absolute-convergence half-plane `{s ∈ ℂ | 3 / 2 < s.re}`;
* on `{s ∈ ℂ | 0 < s.re}` (where Deligne's complex archimedean factor
  `Complex.Gammaℂ s = 2 · (2π)^{-s} · Γ(s)` is holomorphic and nonvanishing),
  `Λ s = (Complex.Gammaℂ s) ^ [K : ℚ] · L s`; and
* across all `s ∈ ℂ`, `Λ` satisfies the completed Hasse–Weil functional equation
  `Λ s = w · N^{1 - s} · Λ (2 - s)`. -/
def HasCompletedEntireHasseWeilL {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (L Λ : ℂ → ℂ) (w : ℤ) (N : ℕ) : Prop :=
  Differentiable ℂ L ∧
  Differentiable ℂ Λ ∧
  (w = 1 ∨ w = -1) ∧
  0 < N ∧
  (∀ s : ℂ, (3 : ℝ) / 2 < s.re → L s = E.LSeries s) ∧
  (∀ s : ℂ, 0 < s.re → Λ s = (Complex.Gammaℂ s) ^ (Module.finrank ℚ K) * L s) ∧
  (∀ s : ℂ, Λ s = (w : ℂ) * (N : ℂ) ^ (1 - s) * Λ (2 - s))

/-- **Unconditional Hasse–Weil Entirety, Entire Quotient Factorization, and `s = 1` Analytic-Rank
Monotonicity Over Non-Totally-Real Icosahedral (`A₅`) Number Fields**:
For every Galois extension `K ⊂ ℂ` of `ℚ` with `Gal(K / ℚ) ≃* A₅` that is not contained in `ℝ`
(`∃ z : K, (z : ℂ).im ≠ 0`), every intermediate number field `F ⊆ K` (including mixed-signature
`(1, 2)` quintic `A₅`-fields and `(2, 2)` sextic `A₅`-fields), and every rational elliptic curve
`W / ℚ`, both `W.LSeries` and `(W.baseChange F).LSeries` admit completed entire Hasse–Weil
continuations `(L_Q, Λ_Q, w_Q, N_Q)` and `(L_F, Λ_F, w_F, N_F)` on `ℂ` such that the Artin-twist
quotient `Q` satisfies `Differentiable ℂ Q` and `L_F s = L_Q s * Q s` for all `s ∈ ℂ`, with finite
order of vanishing at `s = 1`, monotonicity `analyticOrderAt L_Q 1 ≤ analyticOrderAt L_F 1`, and
root-number parity `(-1)^{ord_{s=1} L_F} = w_F`. -/
def Claim.nonTotallyRealIcosahedralHasseWeilEntirety : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K],
    Nonempty ((K ≃ₐ[ℚ] K) ≃* alternatingGroup (Fin 5)) →
    (∃ z : K, (z : ℂ).im ≠ 0) →
    ∀ (F : IntermediateField ℚ ℂ) [NumberField F], F ≤ K →
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      ∃ (L_F L_Q Q Λ_F Λ_Q : ℂ → ℂ) (w_F w_Q : ℤ) (N_F N_Q : ℕ),
        HasCompletedEntireHasseWeilL (W.baseChange F) L_F Λ_F w_F N_F ∧
        HasCompletedEntireHasseWeilL W L_Q Λ_Q w_Q N_Q ∧
        Differentiable ℂ Q ∧
        (∀ s : ℂ, L_F s = L_Q s * Q s) ∧
        analyticOrderAt L_F 1 ≠ ⊤ ∧
        analyticOrderAt L_Q 1 ≤ analyticOrderAt L_F 1 ∧
        (-1 : ℂ) ^ (analyticOrderAt L_F 1).toNat = (w_F : ℂ)

end TruthMines.Results.IcosahedralMixedSignatureHasseWeil
