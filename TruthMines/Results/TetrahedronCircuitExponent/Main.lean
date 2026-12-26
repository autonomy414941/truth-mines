module

public import TruthMines.Results.TetrahedronCircuitExponent.FourthOrderUniversal

/-!
# Division-Free Arithmetic Circuit Exponents for the Unit Tetrahedron and Arbitrary Fourth-Order Tensors

Over **every** field `K` (`[Field K]`), this package establishes unconditional closed-form upper
bounds on the asymptotic division-free `{+, -, ×}` arithmetic circuit complexity
(`asymptoticCircuitSize`) of:

1. **The unit-weight tetrahedron graph tensor `GT_n(K₄)` (`tetrahedronTensor K n`)**:
   * `tetrahedron_asymptoticCircuitSize_le`: for every integer `n ≥ 1`,
     `asymptoticCircuitSize (tetrahedronTensor K n) ≤ n ^ tetrahedronExponentBound`,
     where `tetrahedronExponentBound = 3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2)`.
   * `tetrahedronCircuitExponent_le`: uniformly for every integer `n ≥ 2`,
     `tetrahedronCircuitExponent K n ≤ 3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2) ≈ 3.9559184846`,
     improving the best known upper bound `4 - 23 / 120000 ≈ 3.99980833` of Wang, Cao, Li, and Gao
     (`arXiv:2611.37796v1`, Nov 27, 2026, Proposition 38 & §9.2) and Huanyi Zhou
     (`arXiv:2611.38525v3`, Dec 7, 2026, eq. (39) & Table 4), enlarging the saving below `4`
     from `23 / 120000 ≈ 0.00019167` to `≈ 0.04408152` (nearly `230×`, `≈ 229.99×`).

2. **Every fourth-order tensor `T : (∀ i : S, A i) → K` (`Fintype.card S = 4`, `|A_i| ≤ n`)**:
   * `fourthOrder_asymptoticCircuitSize_le`: for every integer `n ≥ 1`,
     `asymptoticCircuitSize T ≤ n ^ fourthOrderExponentBound`,
     where `fourthOrderExponentBound = 3 / 4 - √2 / 2 + (3 / 4) * √(1 + 4 * √2)`.
   * `fourthOrderCircuitExponent_le`: uniformly for every integer `n ≥ 2`,
     `Real.logb n (asymptoticCircuitSize T) ≤ 3 / 4 - √2 / 2 + (3 / 4) * √(1 + 4 * √2) ≈ 1.9779592423`,
     improving Huanyi Zhou's December 7, 2026 upper bound `γ₄(K) ≤ 2 - 23 / 240000 ≈ 1.99990417`
     (`arXiv:2611.38525v3`, Abstract, §1.6, eq. (39), & Table 5) and enlarging the separation
     below Khoruzhii's fourth-order asymptotic tensor rank barrier `σ₄(K) = 2` from
     `23 / 240000 ≈ 0.00009583` to `≈ 0.02204076` (nearly `230×`, `≈ 229.99×`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TetrahedronCircuitExponent

/-- **Universal Fourth-Order Asymptotic Division-Free Circuit Size Bound**:
Over **every** field `K`, for **every** 4-element leg set `S` (`Fintype.card S = 4`), finite leg
alphabets `A : S → Type*` with `∀ i, Fintype.card (A i) ≤ n` (`n ≥ 1`), and **every** fourth-order
tensor `T : (∀ i : S, A i) → K`,
`asymptoticCircuitSize T ≤ n ^ (3 / 4 - √2 / 2 + (3 / 4) * √(1 + 4 * √2))`. -/
theorem fourthOrder_asymptoticCircuitSize_le (K : Type) [Field K]
    {S : Type*} [Fintype S] (hS : Fintype.card S = 4)
    {A : S → Type*} [∀ i, Fintype (A i)] {n : ℕ} (hn : 1 ≤ n)
    (hA : ∀ i : S, Fintype.card (A i) ≤ n) (T : (∀ i : S, A i) → K) :
    asymptoticCircuitSize T ≤ (n : ℝ) ^ fourthOrderExponentBound := by
  obtain ⟨T₀, hle⟩ := exists_uniform_fourthOrder_bound hS hA T
  exact hle.trans (uniformFourthOrder_asymptoticCircuitSize_le K hn T₀)

/-- **Universal Fourth-Order Division-Free Arithmetic Circuit Exponent Bound**:
Over **every** field `K`, for **every** 4-element leg set `S` (`Fintype.card S = 4`), finite leg
alphabets `A : S → Type*` with `∀ i, Fintype.card (A i) ≤ n` (`n ≥ 2`), and **every** fourth-order
tensor `T : (∀ i : S, A i) → K`,
`Real.logb n (asymptoticCircuitSize T) ≤ 3 / 4 - √2 / 2 + (3 / 4) * √(1 + 4 * √2) ≈ 1.9779592423`. -/
theorem fourthOrderCircuitExponent_le (K : Type) [Field K]
    {S : Type*} [Fintype S] (hS : Fintype.card S = 4)
    {A : S → Type*} [∀ i, Fintype (A i)] {n : ℕ} (hn : 2 ≤ n)
    (hA : ∀ i : S, Fintype.card (A i) ≤ n) (T : (∀ i : S, A i) → K) :
    Real.logb n (asymptoticCircuitSize T) ≤ fourthOrderExponentBound := by
  have hn1 : 1 ≤ n := by omega
  have hn_r : (1 : ℝ) < n := by exact_mod_cast hn
  have hle := fourthOrder_asymptoticCircuitSize_le K hS hn1 hA T
  have hnn := asymptoticCircuitSize_nonneg T
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [← h0, Real.logb_zero]
    exact fourthOrderExponentBound_pos.le
  · calc
      Real.logb n (asymptoticCircuitSize T)
          ≤ Real.logb n ((n : ℝ) ^ fourthOrderExponentBound) :=
            Real.logb_le_logb_of_le hn_r hpos hle
      _ = fourthOrderExponentBound := by
            rw [Real.logb_rpow (by positivity) hn_r.ne']

end TruthMines.TetrahedronCircuitExponent
