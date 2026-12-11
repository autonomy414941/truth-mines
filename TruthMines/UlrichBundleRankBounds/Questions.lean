import TruthMines.Frontier
import TruthMines.UlrichBundleRankBounds.WhitneyChernIdentity
import TruthMines.UlrichBundleRankBounds.KroneckerChernEngine
import TruthMines.UlrichBundleRankBounds.SuperlinearRankBounds
import TruthMines.UlrichBundleRankBounds.AsymptoticRankDivergence

/-!
# Named Questions and Frontier for Numerical Ulrich Chern-Data Rank Bounds on Projective Hypersurfaces

This module registers our machine-checked advances and method obstructions for numerical Chern-data
models (`UlrichHypersurfaceChernData`, `IntegralUlrichHypersurfaceChernData`, and
`WhitneyRankVanishingData`) motivated by the Ulrich case of **Buchweitz–Greuel–Schreyer
Conjecture B** (1987) on projective hypersurfaces `X ⊂ ℙ^{m+1}_k` (`m ≥ 3, D ≥ 2`), together with
the open Chern-positivity and rank-bound frontier:

**Scope & Geometric Step (outside the formal proof):**
The full Buchweitz–Greuel–Schreyer Conjecture B concerns arbitrary non-split arithmetically
Cohen–Macaulay (ACM) vector bundles, which need not admit an Ulrich resolution; every BGS-related
conclusion in this module is scoped strictly to the **Ulrich numerical Chern-data case**.
Geometrically, for an Ulrich bundle `E` of rank `r` on `X ⊂ ℙ^{m+1}_k`, restricting the
Eisenbud–Schreyer linear resolution `0 → O_{ℙ^{m+1}}(-1)^{⊕ r D} → O_{ℙ^{m+1}}^{⊕ r D} → i_* E → 0`
to `X` yields the four-term exact sequence `0 → E(-D) → O_X(-1)^{⊕ r D} → O_X^{⊕ r D} → E → 0`.
Applying Whitney's Chern product formula `c_t(E(-D)) = (1 - h t)^{r D} c_t(E)` in `A^*(X)` and
the line-bundle twist formula, intersecting with hyperplane powers `h^{m-k}` (`1 ≤ k ≤ m`),
taking degrees, and setting `γ_j := (1 / D) deg_X(c_j(E) · h^{m-j})` yields `whitney_four_term`,
while global generation of `E` yields `gamma_nonneg` and Fulton's integral Chow ring yields
`deg_mul_gamma_int`. That geometric construction of `UlrichHypersurfaceChernData` /
`IntegralUlrichHypersurfaceChernData` from an arbitrary Ulrich bundle lies **outside** the formal
Lean proof; all verified theorems below take the numerical Chern-data structure as input.

* **Numerical four-term Whitney identification & Bernoulli power-sum formula**
  (`CharacteristicFreeWhitneyUlrichChernIdentity`), proving uniqueness `γ_j = C_j(r, D)`
  (`0 ≤ j < m`) and `m ≤ (D + 1) r` directly from `UlrichHypersurfaceChernData` (matching the
  characteristic-free / arbitrary-dimension setting without HRR or Weak Lefschetz).
* **All-`D ≥ 2` closure of the `m ≤ 44` linear lower-bound gap for `UlrichHypersurfaceChernData`**
  (`AllDegreeLinearUlrichRankGapClosure`), closing the `6 ≤ n ≤ 42` gap of Lopez, Raychaudhury,
  and Takahashi (`arXiv:2607.03944v2`, Theorem 1, July 20, 2026) on numerical Chern data across
  all `D ≥ 2`.
* **Uniform all-`D ≥ 3` superlinear lower bounds up to `r ≥ 114` for `UlrichHypersurfaceChernData`**
  (`SuperlinearAllDegreeThreeUlrichRankBounds`), reaching `r ≥ 102` at `m ≥ 43` (`2.43×` the
  LRT linear threshold `42`) and `r ≥ 114` at `m ≥ 47`.
* **Integral Chow divisibility and Ulrich-scoped BGS instances on `IntegralUlrichHypersurfaceChernData`**
  (`PositiveCharacteristicUlrichChowDivisibilityAndBGSInstances`), proving `4 ∣ r` (`2 ∣ D, ¬ 8 ∣ D`),
  `3 ∣ r` (`3 ∣ D, ¬ 9 ∣ D`), and `12 ∣ r` (`6 ∣ D, ¬ 8 ∣ D, ¬ 9 ∣ D`) for `m ≥ 5`, and settling
  the Ulrich numerical Chern-data case of BGS Conjecture B on cubic fivefolds/sixfolds
  (`D = 3, m ∈ {5, 6} ⟹ r ≥ 6 > 4`, up to `m ≥ 61 ⟹ r ≥ 297`), quintic fivefolds/sixfolds
  (`D = 5, m ∈ {5, 6} ⟹ r ≥ 4`, up to `m ≥ 61 ⟹ r ≥ 250`), quadrics up to `m = 10` (`r ≥ 16`),
  and sextics for `m ∈ {1..8, 13, 14}` (`m ≥ 13 ⟹ r ≥ 72 > 64 = 2^6`).
* **Positivity-free uniform all-`D ≥ 2` rank divergence for `WhitneyRankVanishingData`**
  (`UniformAllDegreeAllCharacteristicUlrichRankDivergence`), proved via a polynomial Wronskian
  transcendence obstruction on the top-`D`-degree Whitney recurrence without assuming `γ_j ≥ 0`.
* **Sharp method-obstruction barrier at `(m, D, r) = (9, 5, 15)`**
  (`QuinticNinefoldChernAndKTheoryBGSBarrier`), constructing an explicit ambient-integer
  `IntegralUlrichHypersurfaceChernData 9 5 15` model satisfying the full four-term Whitney
  identity, Fulton–Lazarsfeld Chern positivity, integral Chow integrality, and
  Dhillon–Ramanathan–Visscher's topological `KU^0` rank divisibility (`5 ∣ 15`) at sub-BGS rank
  `15 < 16 = 2^4`.
-/

set_option autoImplicit false

namespace TruthMines.UlrichBundleRankBounds

/-! ## Explicit Quintic Ninefold (`m = 9, D = 5, r = 15 < 16`) Method-Obstruction Witness -/

/-- Explicit ambient-integer Chern numbers `γ_j = C_j(15, 5)` (`0 ≤ j ≤ 9`) on a quintic ninefold. -/
def quinticNinefoldRankFifteenGamma : ℕ → ℤ
  | 0 => 1
  | 1 => 30
  | 2 => 435
  | 3 => 4030
  | 4 => 26568
  | 5 => 131472
  | 6 => 502920
  | 7 => 1512720
  | 8 => 3598452
  | 9 => 6679640
  | _ => 0

private def quinticNinefoldWhitneySumZ (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1),
    ((Nat.choose (15 * 5) (k - j) : ℤ) -
      (Nat.choose (15 - j) (k - j) : ℤ) * (5 : ℤ) ^ (k - j)) *
      (-1 : ℤ) ^ (k - j) * quinticNinefoldRankFifteenGamma j

private theorem quinticNinefoldWhitneySumZ_eq_zero (k : ℕ) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    quinticNinefoldWhitneySumZ k = 0 := by
  have hk_cases :
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
    omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit `IntegralUlrichHypersurfaceChernData 9 5 15` model demonstrating that the four-term
Whitney resolution identity, Fulton–Lazarsfeld Chern positivity, ambient/integral Chow integrality,
and `KU^0` divisibility (`5 ∣ 15`) are jointly satisfied at sub-BGS rank `15 < 16 = 2^4`. -/
def quinticNinefoldRankFifteenModel : IntegralUlrichHypersurfaceChernData 9 5 15 where
  gamma := fun j => (quinticNinefoldRankFifteenGamma j : ℚ)
  gamma_zero := rfl
  gamma_nonneg := fun j hj => by
    have hz : (0 : ℤ) ≤ quinticNinefoldRankFifteenGamma j := by
      have hj_cases :
          j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨
          j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
        omega
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact_mod_cast hz
  gamma_eq_zero_of_gt_rank := fun j hrj hjm => by omega
  whitney_four_term := fun k hk1 hk9 => by
    have hz := quinticNinefoldWhitneySumZ_eq_zero k hk1 hk9
    have hq : ((quinticNinefoldWhitneySumZ k : ℤ) : ℚ) = 0 := by exact_mod_cast hz
    unfold quinticNinefoldWhitneySumZ at hq
    push_cast at hq
    exact hq
  deg_mul_gamma_int := fun j _ =>
    ⟨5 * quinticNinefoldRankFifteenGamma j, by push_cast; rfl⟩

/-! ## Settled questions -/

/-- **Numerical Whitney Identification and Linear Rank-Vanishing Bound**:
for any `d : UlrichHypersurfaceChernData m D r` (`D ≥ 1`), the four-term Whitney identity and rank
vanishing force `γ_j = C_j(r, D)` for all `j < m` (`ulrichPowerSum D j = (D^{j+1} / (j + 1)) *
(B_{j+1}(1) - B_{j+1}(1 - D⁻¹))`), and for `D ≥ 2, r ≥ 1` force `m ≤ (D + 1) * r`. The geometric
passage from an Ulrich bundle on `X` to `UlrichHypersurfaceChernData` lies outside the formal
proof. -/
@[open_question, search_keys "Ulrich bundle" "Chern classes" "Whitney formula" "hypersurface" "positive characteristic" "2612.10140"]
def CharacteristicFreeWhitneyUlrichChernIdentity : Prop :=
  (∀ {D : ℚ}, D ≠ 0 → ∀ j : ℕ,
    ulrichPowerSum D j =
      D ^ (j + 1) / ((j + 1 : ℕ) : ℚ) *
        ((Polynomial.bernoulli (j + 1)).eval 1 -
          (Polynomial.bernoulli (j + 1)).eval (1 - D⁻¹))) ∧
  (∀ {m D r : ℕ} (d : UlrichHypersurfaceChernData m D r), 1 ≤ D →
    ∀ j < m, d.gamma j = ulrichChern (r : ℚ) (D : ℚ) j) ∧
  (∀ {m D r : ℕ}, Nonempty (UlrichHypersurfaceChernData m D r) →
    1 ≤ r → 2 ≤ D → m ≤ (D + 1) * r)

/-- Unconditional formal proof of `CharacteristicFreeWhitneyUlrichChernIdentity`. -/
theorem characteristicFreeWhitneyUlrichChernIdentity_proved :
    CharacteristicFreeWhitneyUlrichChernIdentity :=
  ⟨fun hD j => ulrichPowerSum_eq_bernoulli_diff hD j,
   fun d hD j hj => d.gamma_eq_ulrichChern hD j hj,
   fun ⟨d⟩ hr hD => d.linear_degree_rank_bound hr hD⟩

/-- **All-`D ≥ 2` Closure of the `m ≤ 44` Linear Rank Lower-Bound Gap for Numerical Chern Data**
(closing the `6 ≤ n ≤ 42` numerical Chern-data gap corresponding to Lopez–Raychaudhury–Takahashi,
`arXiv:2607.03944v2`, Theorem 1): for every `3 ≤ m ≤ 44`, `2 ≤ D`, and `1 ≤ r`, any
`Nonempty (UlrichHypersurfaceChernData m D r)` forces `2 * ((m - 1) / 2) ≤ r`
(`m - 1 ≤ r` for odd `m` and `m - 2 ≤ r` for even `m`). -/
@[open_question, search_keys "Ulrich complexity" "hypersurface" "linear lower bound" "Lopez" "Raychaudhury" "Takahashi" "2607.03944"]
def AllDegreeLinearUlrichRankGapClosure : Prop :=
  ∀ {m D r : ℕ}, 3 ≤ m → m ≤ 44 → 2 ≤ D → 1 ≤ r →
    Nonempty (UlrichHypersurfaceChernData m D r) → 2 * ((m - 1) / 2) ≤ r

/-- Unconditional formal proof of `AllDegreeLinearUlrichRankGapClosure`. -/
theorem allDegreeLinearUlrichRankGapClosure_proved :
    AllDegreeLinearUlrichRankGapClosure :=
  fun hm3 hm44 hD hr ⟨d⟩ => ulrich_rank_linear_bound_all_deg_ge_two_dim_le_44 d hm3 hm44 hD hr

/-- **Uniform All-`D ≥ 3` Superlinear Lower Bounds for `UlrichHypersurfaceChernData`**:
across all `D ≥ 3` and `r ≥ 1`, any `Nonempty (UlrichHypersurfaceChernData m D r)` forces
`m ≥ 13 ⟹ r ≥ 15`, `m ≥ 22 ⟹ r ≥ 34`, `m ≥ 31 ⟹ r ≥ 60`, `m ≥ 43 ⟹ r ≥ 102`, and
`m ≥ 47 ⟹ r ≥ 114`. Constructing `UlrichHypersurfaceChernData` from an arbitrary Ulrich bundle
lies outside the formal proof. -/
@[open_question, search_keys "Ulrich bundle" "superlinear lower bound" "Chern positivity" "hypersurface" "2607.03944" "2612.10140"]
def SuperlinearAllDegreeThreeUlrichRankBounds : Prop :=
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

/-- Unconditional formal proof of `SuperlinearAllDegreeThreeUlrichRankBounds`. -/
theorem superlinearAllDegreeThreeUlrichRankBounds_proved :
    SuperlinearAllDegreeThreeUlrichRankBounds :=
  ⟨fun hm hD hr ⟨d⟩ => ulrich_rank_ge_15_of_dim_ge_13 d hm hD hr,
   fun hm hD hr ⟨d⟩ => ulrich_rank_ge_34_of_dim_ge_22 d hm hD hr,
   fun hm hD hr ⟨d⟩ => ulrich_rank_ge_60_of_dim_ge_31 d hm hD hr,
   fun hm hD hr ⟨d⟩ => ulrich_rank_ge_102_of_dim_ge_43 d hm hD hr,
   fun hm hD hr ⟨d⟩ => ulrich_rank_ge_114_of_dim_ge_47 d hm hD hr⟩

/-- **Integral Chow Divisibility and Ulrich-Scoped BGS Instances on Numerical Chern Data**:
assuming `Nonempty (IntegralUlrichHypersurfaceChernData m D r)` (which takes the integrality
condition `D · γ_j ∈ ℤ` as input; constructing this structure from an arbitrary Ulrich bundle
lies outside the formal proof), divisibility forces `4 ∣ r` (`m ≥ 5, 2 ∣ D, ¬ 8 ∣ D`), `3 ∣ r`
(`m ≥ 5, 3 ∣ D, ¬ 9 ∣ D`), and `12 ∣ r` (`m ≥ 5, 6 ∣ D, ¬ 8 ∣ D, ¬ 9 ∣ D`), and combines with
Chern nonnegativity to settle the Ulrich numerical Chern-data case of Buchweitz–Greuel–Schreyer
Conjecture B (scoped to the Ulrich case, not general non-split ACM bundles) on cubic
fivefolds/sixfolds (`D = 3, m ≥ 5 ⟹ r ≥ 6 > 4`, up to `m ≥ 61 ⟹ r ≥ 297`), quintic
fivefolds/sixfolds (`D = 5, m ≥ 5 ⟹ r ≥ 4`, up to `m ≥ 61 ⟹ r ≥ 250`), quadrics up to `m = 10`
(`r ≥ 16`), and sextics for `m ∈ {1..8, 13, 14}` (`D = 6, m ≥ 5 ⟹ r ≥ 12`,
`m ≥ 13 ⟹ r ≥ 72 > 64 = 2^6`). -/
@[open_question, search_keys "Buchweitz Greuel Schreyer" "Ulrich bundle" "positive characteristic" "cubic fivefold" "sextic hypersurface" "2612.10140"]
def PositiveCharacteristicUlrichChowDivisibilityAndBGSInstances : Prop :=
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

/-- Unconditional formal proof of `PositiveCharacteristicUlrichChowDivisibilityAndBGSInstances`. -/
theorem positiveCharacteristicUlrichChowDivisibilityAndBGSInstances_proved :
    PositiveCharacteristicUlrichChowDivisibilityAndBGSInstances :=
  ⟨fun ⟨d⟩ hm h2 h8 => d.four_dvd_rank_of_even_not_eight_dvd hm h2 h8,
   fun ⟨d⟩ hm h3 h9 => d.three_dvd_rank_of_three_not_nine_dvd hm h3 h9,
   fun ⟨d⟩ hm h6 h8 h9 => d.twelve_dvd_rank_of_six_dvd hm h6 h8 h9,
   fun ⟨d⟩ hm hr => ulrich_cubic_rank_ge_6_of_dim_ge_5 d hm hr,
   fun ⟨d⟩ hm hr => ulrich_cubic_rank_ge_297_of_dim_ge_61 d hm hr,
   fun ⟨d⟩ hm hr => ulrich_quintic_rank_ge_4_of_dim_ge_5 d hm hr,
   fun ⟨d⟩ hm hr => ulrich_quintic_rank_ge_250_of_dim_ge_61 d hm hr,
   fun ⟨d⟩ hm hr => ulrich_quadric_rank_ge_16_of_dim_ge_10 d hm hr,
   fun ⟨d⟩ hm hr => ulrich_sextic_rank_ge_72_of_dim_ge_13 d hm hr⟩

/-- **Positivity-Free Uniform All-Degree (`D ≥ 2`) Rank Divergence on Numerical Chern Data**:
for every target rank `R`, there exists `M` such that for all `m ≥ M`, all `D ≥ 2`, and all
`r ≥ 1`, any `WhitneyRankVanishingData m D r` (without assuming `γ_j ≥ 0`) — and hence any
`UlrichHypersurfaceChernData m D r` — satisfies `R ≤ r`. Constructing these structures from an
arbitrary Ulrich bundle lies outside the formal proof. -/
@[open_question, search_keys "Ulrich bundle" "rank divergence" "positive characteristic" "Wronskian" "2503.13396" "2607.03944"]
def UniformAllDegreeAllCharacteristicUlrichRankDivergence : Prop :=
  (∀ R : ℕ, ∃ M : ℕ, ∀ {m D r : ℕ}, M ≤ m → 2 ≤ D → 1 ≤ r →
    Nonempty (WhitneyRankVanishingData m D r) → R ≤ r) ∧
  (∀ R : ℕ, ∃ M : ℕ, ∀ {m D r : ℕ}, M ≤ m → 2 ≤ D → 1 ≤ r →
    Nonempty (UlrichHypersurfaceChernData m D r) → R ≤ r)

/-- Unconditional formal proof of `UniformAllDegreeAllCharacteristicUlrichRankDivergence`. -/
theorem uniformAllDegreeAllCharacteristicUlrichRankDivergence_proved :
    UniformAllDegreeAllCharacteristicUlrichRankDivergence :=
  ⟨whitney_rank_unbounded_uniform_all_deg_all_char,
   ulrich_rank_unbounded_uniform_all_deg_all_char⟩

/-- **Quintic Ninefold Method-Obstruction Barrier Against Pure Chern + `KU^0` Proofs of the Ulrich
Case of BGS (`(m, D, r) = (9, 5, 15 < 16 = 2^4`)**:
there exists an explicit `d : IntegralUlrichHypersurfaceChernData 9 5 15` whose Chern numbers are
all ambient integers (`∀ j ≤ 9, ∃ z : ℤ, d.gamma j = z`), strictly nonnegative, satisfy the full
four-term Whitney resolution identity, rank vanishing, integral Chow integrality, and
Dhillon–Ramanathan–Visscher's topological `KU^0` divisibility `5^{⌊⌊(9-1)/2⌋ / (5-1)⌋} ∣ 15`,
yet satisfy `15 < 2^{⌊(9-1)/2⌋}`. -/
@[open_question, search_keys "Ulrich bundle" "quintic ninefold" "K-theory obstruction" "Chern positivity barrier" "Buchweitz Greuel Schreyer" "2612.10140"]
def QuinticNinefoldChernAndKTheoryBGSBarrier : Prop :=
  ∃ d : IntegralUlrichHypersurfaceChernData 9 5 15,
    (∀ j ≤ 9, ∃ z : ℤ, d.gamma j = (z : ℚ)) ∧
    5 ^ (((9 - 1) / 2) / (5 - 1)) ∣ 15 ∧
    15 < 2 ^ ((9 - 1) / 2)

/-- Unconditional formal proof of `QuinticNinefoldChernAndKTheoryBGSBarrier`. -/
theorem quinticNinefoldChernAndKTheoryBGSBarrier_proved :
    QuinticNinefoldChernAndKTheoryBGSBarrier :=
  ⟨quinticNinefoldRankFifteenModel,
   fun j _ => ⟨quinticNinefoldRankFifteenGamma j, rfl⟩,
   by decide,
   by decide⟩

/-! ## Open questions -/

/-- **All-Dimension, All-`D ≥ 2` Linear Ulrich Chern-Data Lower Bound**
(settled for `3 ≤ m ≤ 44` in `AllDegreeLinearUlrichRankGapClosure`; open for general `m ≥ 45`
across `D ≥ 2`): does `UlrichHypersurfaceChernData m D r` force `2 * ((m - 1) / 2) ≤ r` for
every `m ≥ 3`, every `D ≥ 2`, and every `r ≥ 1`? -/
@[open_question, search_keys "Ulrich complexity" "linear lower bound" "positive characteristic" "all degrees" "2607.03944"]
def AllDimensionCharacteristicFreeLinearUlrichBoundConjecture : Prop :=
  ∀ m D r : ℕ, 3 ≤ m → 2 ≤ D → 1 ≤ r →
    Nonempty (UlrichHypersurfaceChernData m D r) → 2 * ((m - 1) / 2) ≤ r

/-- **Quadratic Asymptotic Threshold Conjecture for Ulrich Chern Data (`D ≥ 3`)**:
does there exist an absolute rational constant `c > 0` such that for every dimension `m ≥ 3`,
every degree `D ≥ 3`, and every `r ≥ 1`, the numerical Chern-data axioms
`UlrichHypersurfaceChernData m D r` alone force `c * m^2 ≤ r`? -/
@[open_question, search_keys "Ulrich bundle" "Chern positivity" "quadratic lower bound" "hypersurface rank" "2612.10140" "2607.03944"]
def QuadraticUlrichChernPositivityThresholdConjecture : Prop :=
  ∃ c : ℚ, 0 < c ∧
    ∀ m D r : ℕ, 3 ≤ m → 3 ≤ D → 1 ≤ r →
      Nonempty (UlrichHypersurfaceChernData m D r) → c * (m : ℚ) ^ 2 ≤ (r : ℚ)

end TruthMines.UlrichBundleRankBounds
