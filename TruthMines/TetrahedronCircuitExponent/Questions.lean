import TruthMines.Frontier
import TruthMines.TetrahedronCircuitExponent.Main

/-!
# Named Questions and Frontier for Tetrahedron and Fourth-Order Arithmetic Circuit Exponents

Over every field `K`, let `asymptoticCircuitSize T` denote the asymptotic division-free `{+, -, ×}`
arithmetic circuit size `limsup_{N → ∞} C_K(T^{⊗ N})^(1 / N)` of the formal set-multilinear
coefficient polynomial `coeffPoly T` (`TruthMines.TetrahedronCircuitExponent.Circuit`).

Prior bounds:
* **Unit-weight tetrahedron graph tensor `GT_n(K₄)` (`tetrahedronTensor K n`)**:
  Wang, Cao, Li, and Gao (`arXiv:2611.37796v1`, Nov 27, 2026, Proposition 38 & §9.2) proved the
  two-sided bounds `27 / 8 ≤ τ(K₄) ≤ 4 - 23 / 120000 ≈ 3.99980833`, and Huanyi Zhou
  (`arXiv:2611.38525v3`, Dec 7, 2026, eq. (39) & Table 4) identified the division-free circuit
  exponent `Γ^C_K(K₄)` with `τ(K₄)`.
* **Universal worst-format fourth-order circuit exponent `γ₄(K)`**:
  While Khoruzhii (2026) proved that the universal fourth-order asymptotic tensor rank exponent is
  locked at `σ₄(K) = 2`, Brand, Curticapean, Kaski, Li, Orzel, Seppelt, and Wang (CCC 2026,
  `arXiv:2602.11975`) initiated breaking the rank barrier for higher-order circuit exponents via
  `K_d` complete-graph contraction, and Huanyi Zhou (`arXiv:2611.38525v3`, Dec 7, 2026, Abstract,
  §1.6, eq. (39), & Table 5) proved `γ₄(K) ≤ 2 - 23 / 240000 ≈ 1.99990417`.

This module registers our two settled closed-form bounds over **every** field `K` (holding
uniformly for every integer base `n ≥ 2`):
* `TetrahedronCircuitExponentBound` (`tetrahedronCircuitExponentBound_proved`):
  `tetrahedronCircuitExponent K n ≤ 3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2) ≈ 3.9559184846`.
* `FourthOrderUniversalCircuitExponentBound` (`fourthOrderUniversalCircuitExponentBound_proved`):
  `Real.logb n (asymptoticCircuitSize T) ≤ 3 / 4 - √2 / 2 + (3 / 4) * √(1 + 4 * √2) ≈ 1.9779592423`
  for every fourth-order tensor `T` of leg dimensions at most `n` (`n ≥ 2`),

together with two open upper-bound questions consistent with all known lower bounds
(`TetrahedronCircuitExponentTwentySevenEighths` matching the `27 / 8 = 3.375` lower bound of
Wang–Cao–Li–Gao Proposition 38, and `FourthOrderCircuitExponentThreeHalves` asking whether
`γ₄(K) ≤ 3 / 2`) for `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.TetrahedronCircuitExponent

/-! ## Settled closed-form upper bounds -/

/-- **Unit-Tetrahedron Division-Free Arithmetic Circuit Exponent Bound**:
Over every field `K` and uniformly for every integer `n ≥ 2`, the unit-weight tetrahedron graph
tensor `tetrahedronTensor K n` satisfies
`tetrahedronCircuitExponent K n ≤ 3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2) ≈ 3.9559184846`. -/
@[open_question, search_keys "tetrahedron graph tensor" "K_4" "arithmetic circuit exponent" "Wang Cao Li Gao 2611.37796" "Huanyi Zhou 2611.38525"]
def TetrahedronCircuitExponentBound : Prop :=
  ∀ (K : Type) [Field K] {n : ℕ}, 2 ≤ n →
    tetrahedronCircuitExponent K n ≤
      3 / 2 - Real.sqrt 2 + 3 / 2 * Real.sqrt (1 + 4 * Real.sqrt 2)

/-- Proof of `TetrahedronCircuitExponentBound` from `tetrahedronCircuitExponent_le`. -/
theorem tetrahedronCircuitExponentBound_proved : TetrahedronCircuitExponentBound :=
  fun K _ _ hn => tetrahedronCircuitExponent_le K hn

/-- **Universal Fourth-Order Division-Free Arithmetic Circuit Exponent Bound**:
Over every field `K`, for every 4-element leg set `S` (`Fintype.card S = 4`), finite leg alphabets
`A : S → Type` with `∀ i, Fintype.card (A i) ≤ n` (`n ≥ 2`), and every fourth-order tensor
`T : (∀ i : S, A i) → K`,
`Real.logb n (asymptoticCircuitSize T) ≤ 3 / 4 - √2 / 2 + (3 / 4) * √(1 + 4 * √2) ≈ 1.9779592423`. -/
@[open_question, search_keys "fourth-order tensor" "universal circuit exponent" "gamma_4" "Huanyi Zhou 2611.38525" "Brand Curticapean Kaski 2602.11975"]
def FourthOrderUniversalCircuitExponentBound : Prop :=
  ∀ (K : Type) [Field K] (S : Type) [Fintype S], Fintype.card S = 4 →
    ∀ (A : S → Type) [∀ i, Fintype (A i)] {n : ℕ}, 2 ≤ n →
      (∀ i : S, Fintype.card (A i) ≤ n) →
        ∀ (T : (∀ i : S, A i) → K),
          Real.logb n (asymptoticCircuitSize T) ≤
            3 / 4 - Real.sqrt 2 / 2 + 3 / 4 * Real.sqrt (1 + 4 * Real.sqrt 2)

/-- Proof of `FourthOrderUniversalCircuitExponentBound` from `fourthOrderCircuitExponent_le`. -/
theorem fourthOrderUniversalCircuitExponentBound_proved :
    FourthOrderUniversalCircuitExponentBound :=
  fun K _ _ _ hS _ _ _ hn hA T => fourthOrderCircuitExponent_le K hS hn hA T

/-! ## Open upper-bound questions -/

/-- **Matching the `27 / 8` Lower Bound for the Unit-Tetrahedron Arithmetic Circuit Exponent**:
Wang, Cao, Li, and Gao (`arXiv:2611.37796v1`, Proposition 38; cf. Zhou `arXiv:2611.38525v3`,
eq. (39)) proved the unconditional lower bound `27 / 8 ≤ Γ^C_K(K₄)` over every field `K`.
Does the matching upper bound `tetrahedronCircuitExponent K n ≤ 27 / 8` hold for every integer
`n ≥ 2` over every field `K`? -/
@[open_question, search_keys "tetrahedron graph tensor" "K_4" "circuit exponent 27/8" "Wang Cao Li Gao Proposition 38" "Huanyi Zhou 2611.38525"]
def TetrahedronCircuitExponentTwentySevenEighths : Prop :=
  ∀ (K : Type) [Field K] {n : ℕ}, 2 ≤ n →
    tetrahedronCircuitExponent K n ≤ 27 / 8

/-- **Upper-Bound Question `γ₄(K) ≤ 3 / 2` for Fourth-Order Tensors**:
Does every fourth-order tensor of format `(≤ n, ≤ n, ≤ n, ≤ n)` over a field `K` (`n ≥ 2`) admit
base-`n` asymptotic division-free arithmetic circuit exponent at most `3 / 2`? (Any bound obtained
solely by reducing `T^{⊗ 4 M}` to `GT_{(n^2)^M}(K₄)` is limited to half of the `K₄` lower bound
`27 / 8`, namely `27 / 16 = 1.6875`, so reaching `3 / 2` would require bypassing the `K₄`
graph-tensor reduction.) -/
@[open_question, search_keys "fourth-order tensor" "universal circuit exponent" "gamma_4" "3/2 upper bound" "Huanyi Zhou 2611.38525"]
def FourthOrderCircuitExponentThreeHalves : Prop :=
  ∀ (K : Type) [Field K] (S : Type) [Fintype S], Fintype.card S = 4 →
    ∀ (A : S → Type) [∀ i, Fintype (A i)] {n : ℕ}, 2 ≤ n →
      (∀ i : S, Fintype.card (A i) ≤ n) →
        ∀ (T : (∀ i : S, A i) → K),
          Real.logb n (asymptoticCircuitSize T) ≤ 3 / 2

end TruthMines.TetrahedronCircuitExponent
