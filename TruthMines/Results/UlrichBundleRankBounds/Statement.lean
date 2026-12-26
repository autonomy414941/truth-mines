module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Statements for Numerical Ulrich Chern-Data Rank Bounds on Projective Hypersurfaces

Defines the normalized Ulrich Newton power sums `ulrichPowerSum`, universal Ulrich Chern
coefficients `ulrichChern`, and the three numerical Chern-data structures
`UlrichHypersurfaceChernData`, `IntegralUlrichHypersurfaceChernData`, and
`WhitneyRankVanishingData`, together with the six settled headline claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UlrichBundleRankBounds

open Finset Polynomial

/-- Normalized Ulrich Newton power sums `p̃_j(D) = p_j(r, D) / r`, defined by
`p̃_0(D) = 1` and `(j + 1) p̃_j(D) = (-1)^j - ∑_{i=0}^{j-1} choose(j + 1, i) (-D)^{j - i} p̃_i(D)`
(`arXiv:2612.10140v1`, Lemma 5.4). -/
def ulrichPowerSum (D : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    ((-1 : ℚ) ^ (n + 1) -
      ∑ i ∈ (Finset.range (n + 1)).attach,
        (Nat.choose (n + 2) i.1 : ℚ) * (-D) ^ (n + 1 - i.1) *
          ulrichPowerSum D i.1) / ((n + 2 : ℕ) : ℚ)
termination_by j => j
decreasing_by
  exact Finset.mem_range.1 i.2

/-- Universal rational Ulrich Chern coefficients `C_j(r, D)` defined by `C_0(r, D) = 1` and
`j * C_j(r, D) = r * ∑_{i=1}^j (-1)^{i-1} p̃_i(D) C_{j-i}(r, D)`
(`arXiv:2612.10140v1`, Lemma 5.4). -/
def ulrichChern (r D : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (r * ∑ i ∈ (Finset.Icc 1 (n + 1)).attach,
      (-1 : ℚ) ^ (i.1 - 1) * ulrichPowerSum D i.1 *
        ulrichChern r D (n + 1 - i.1)) / ((n + 1 : ℕ) : ℚ)
termination_by j => j
decreasing_by
  have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.1 i.2).1
  omega

/-- Numerical Chern-data axioms modeling the normalized Chow-ring intersection numbers
`γ_j = (1/D) deg(c_j(E) · h^{m-j})` of a rank-`r` Ulrich vector bundle `E` on an `m`-dimensional
degree-`D` projective hypersurface `X ⊂ ℙ^{m+1}_k` over an algebraically closed field `k` of
arbitrary characteristic `char(k) ≥ 0`. The geometric passage from `E` (via its four-term
resolution, hyperplane intersection, and degree map) to this structure lies outside the formal
proof. -/
structure UlrichHypersurfaceChernData (m D r : ℕ) where
  gamma : ℕ → ℚ
  gamma_zero : gamma 0 = 1
  gamma_nonneg : ∀ j, j ≤ m → 0 ≤ gamma j
  gamma_eq_zero_of_gt_rank : ∀ j, r < j → j ≤ m → gamma j = 0
  whitney_four_term :
    ∀ k, 1 ≤ k → k ≤ m →
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose (r * D) (k - j) : ℚ) -
          (Nat.choose (r - j) (k - j) : ℚ) * (D : ℚ) ^ (k - j)) *
          (-1 : ℚ) ^ (k - j) * gamma j = 0

/-- Numerical Ulrich Chern data additionally recording Fulton's integral Chow integrality
`deg_X(c_j(E) · h^{m-j}) = D · γ_j ∈ ℤ` for all `0 ≤ j ≤ m`. -/
structure IntegralUlrichHypersurfaceChernData (m D r : ℕ)
    extends UlrichHypersurfaceChernData m D r where
  /-- Integrality of `deg(c_j(E) · h^{m-j}) = D · γ_j` for all `0 ≤ j ≤ m`. -/
  deg_mul_gamma_int : ∀ j ≤ m, ∃ z : ℤ, (D : ℚ) * gamma j = (z : ℚ)

/-- Positivity-free numerical Whitney + rank-vanishing data on an `m`-dimensional degree-`D`
hypersurface without assuming `γ_j ≥ 0`. -/
structure WhitneyRankVanishingData (m D r : ℕ) where
  gamma : ℕ → ℚ
  gamma_zero : gamma 0 = 1
  gamma_eq_zero_of_gt_rank : ∀ j, r < j → j ≤ m → gamma j = 0
  whitney_four_term :
    ∀ k, 1 ≤ k → k ≤ m →
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose (r * D) (k - j) : ℚ) -
          (Nat.choose (r - j) (k - j) : ℚ) * (D : ℚ) ^ (k - j)) *
          (-1 : ℚ) ^ (k - j) * gamma j = 0

/-- **Numerical Whitney Identification and Linear Rank-Vanishing Bound**:
for any `d : UlrichHypersurfaceChernData m D r` (`D ≥ 1`), the four-term Whitney identity and rank
vanishing force `γ_j = C_j(r, D)` for all `j < m` (`ulrichPowerSum D j = (D^{j+1} / (j + 1)) *
(B_{j+1}(1) - B_{j+1}(1 - D⁻¹))`), and for `D ≥ 2, r ≥ 1` force `m ≤ (D + 1) * r`. -/
def Claim.characteristicFreeWhitneyUlrichChernIdentity : Prop :=
  (∀ {D : ℚ}, D ≠ 0 → ∀ j : ℕ,
    ulrichPowerSum D j =
      D ^ (j + 1) / ((j + 1 : ℕ) : ℚ) *
        ((Polynomial.bernoulli (j + 1)).eval 1 -
          (Polynomial.bernoulli (j + 1)).eval (1 - D⁻¹))) ∧
  (∀ {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r), 1 ≤ D →
    ∀ j < m, d.gamma j = ulrichChern (r : ℚ) (D : ℚ) j) ∧
  (∀ {m D r : ℕ}, Nonempty (UlrichHypersurfaceChernData m D r) →
    1 ≤ r → 2 ≤ D → m ≤ (D + 1) * r)

/-- **All-`D ≥ 2` Closure of the `m ≤ 44` Linear Rank Lower-Bound Gap for Numerical Chern Data**:
for every `3 ≤ m ≤ 44`, `2 ≤ D`, and `1 ≤ r`, any `Nonempty (UlrichHypersurfaceChernData m D r)`
forces `2 * ((m - 1) / 2) ≤ r`. -/
def Claim.allDegreeLinearUlrichRankGapClosure : Prop :=
  ∀ {m D r : ℕ}, 3 ≤ m → m ≤ 44 → 2 ≤ D → 1 ≤ r →
    Nonempty (UlrichHypersurfaceChernData m D r) → 2 * ((m - 1) / 2) ≤ r

/-- **Uniform All-`D ≥ 3` Superlinear Lower Bounds for `UlrichHypersurfaceChernData`**:
across all `D ≥ 3` and `r ≥ 1`, any `Nonempty (UlrichHypersurfaceChernData m D r)` forces
`m ≥ 13 ⟹ r ≥ 15`, `m ≥ 22 ⟹ r ≥ 34`, `m ≥ 31 ⟹ r ≥ 60`, `m ≥ 43 ⟹ r ≥ 102`, and
`m ≥ 47 ⟹ r ≥ 114`. -/
def Claim.superlinearDegreeGe3UlrichRankBounds : Prop :=
  (∀ {m D r : ℕ}, 13 ≤ m → 3 ≤ D → 1 ≤ r →
    Nonempty (UlrichHypersurfaceChernData m D r) → 15 ≤ r) ∧
  (∀ {m D r : ℕ}, 22 ≤ m → 3 ≤ D → 1 ≤ r →
    Nonempty (UlrichHypersurfaceChernData m D r) → 34 ≤ r) ∧
  (∀ {m D r : ℕ}, 31 ≤ m → 3 ≤ D → 1 ≤ r →
    Nonempty (UlrichHypersurfaceChernData m D r) → 60 ≤ r) ∧
  (∀ {m D r : ℕ}, 43 ≤ m → 3 ≤ D → 1 ≤ r →
    Nonempty (UlrichHypersurfaceChernData m D r) → 102 ≤ r) ∧
  (∀ {m D r : ℕ}, 47 ≤ m → 3 ≤ D → 1 ≤ r →
    Nonempty (UlrichHypersurfaceChernData m D r) → 114 ≤ r)

/-- **Integral Chow Divisibility and Ulrich-Scoped BGS Instances on Numerical Chern Data**. -/
def Claim.positiveCharacteristicUlrichChowDivisibilityAndBGSInstances : Prop :=
  (∀ {m D r : ℕ}, Nonempty (IntegralUlrichHypersurfaceChernData m D r) →
    5 ≤ m → 2 ∣ D → ¬ 8 ∣ D → 4 ∣ r) ∧
  (∀ {m D r : ℕ}, Nonempty (IntegralUlrichHypersurfaceChernData m D r) →
    5 ≤ m → 3 ∣ D → ¬ 9 ∣ D → 3 ∣ r) ∧
  (∀ {m D r : ℕ}, Nonempty (IntegralUlrichHypersurfaceChernData m D r) →
    5 ≤ m → 6 ∣ D → ¬ 8 ∣ D → ¬ 9 ∣ D → 12 ∣ r) ∧
  (∀ {m r : ℕ}, Nonempty (IntegralUlrichHypersurfaceChernData m 3 r) →
    5 ≤ m → 1 ≤ r → 6 ≤ r) ∧
  (∀ {m r : ℕ}, Nonempty (IntegralUlrichHypersurfaceChernData m 3 r) →
    61 ≤ m → 1 ≤ r → 297 ≤ r) ∧
  (∀ {m r : ℕ}, Nonempty (IntegralUlrichHypersurfaceChernData m 5 r) →
    5 ≤ m → 1 ≤ r → 4 ≤ r) ∧
  (∀ {m r : ℕ}, Nonempty (IntegralUlrichHypersurfaceChernData m 5 r) →
    61 ≤ m → 1 ≤ r → 250 ≤ r) ∧
  (∀ {m r : ℕ}, Nonempty (IntegralUlrichHypersurfaceChernData m 2 r) →
    10 ≤ m → 1 ≤ r → 16 ≤ r) ∧
  (∀ {m r : ℕ}, Nonempty (IntegralUlrichHypersurfaceChernData m 6 r) →
    13 ≤ m → 1 ≤ r → 72 ≤ r)

/-- **Positivity-Free Uniform All-Degree (`D ≥ 2`) Rank Divergence on Numerical Chern Data**. -/
def Claim.uniformAllDegreeAllCharacteristicUlrichRankDivergence : Prop :=
  (∀ R : ℕ, ∃ M : ℕ, ∀ {m D r : ℕ}, M ≤ m → 2 ≤ D → 1 ≤ r →
    Nonempty (WhitneyRankVanishingData m D r) → R ≤ r) ∧
  (∀ R : ℕ, ∃ M : ℕ, ∀ {m D r : ℕ}, M ≤ m → 2 ≤ D → 1 ≤ r →
    Nonempty (UlrichHypersurfaceChernData m D r) → R ≤ r)

/-- **Quintic Ninefold Method-Obstruction Barrier Against Pure Chern + `KU^0` Proofs of the Ulrich
Case of BGS (`(m, D, r) = (9, 5, 15 < 16 = 2^4`)**. -/
def Claim.quinticNinefoldChernAndKTheoryBGSBarrier : Prop :=
  ∃ d : IntegralUlrichHypersurfaceChernData 9 5 15,
    (∀ j ≤ 9, ∃ z : ℤ, d.gamma j = (z : ℚ)) ∧
    5 ^ (((9 - 1) / 2) / (5 - 1)) ∣ 15 ∧
    15 < 2 ^ ((9 - 1) / 2)

end TruthMines.Results.UlrichBundleRankBounds
