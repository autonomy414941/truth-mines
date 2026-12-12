import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Waring's Problem for Positive Cubes: Core Definitions, Maillet's Lower Bound, and Dickson Ascent

In 1770, Edward Waring asked for the smallest number of cubes needed to represent every positive
integer (`g(3) = 9`, Wieferich 1909 and Kempner 1912, with `23` and `239` the sole 9-cube integers
by Dickson 1939) and every sufficiently large integer (`G(3)`). Following Jacobi's 1851 analysis of
Dase's cube tables, Linnik (1943) proved `G(3) ≤ 7` and Siksek (2016, `arXiv:1505.00647`) proved
Jacobi's seven-cube observation (`∀ N > 454`, at most seven positive cubes suffice), leaving open:

* **Waring's Six-Cubes Conjecture (`WaringSixCubesConjecture`, `G(3) ≤ 6`)**: every sufficiently
  large positive integer is a sum of at most six positive cubes;
* **Jacobi's 1851 Six-Cubes Conjecture (`JacobiSixCubesConjecture`)**: every integer `N > 8042` is
  a sum of at most six positive cubes;
* **Waring's Four-Cubes Conjecture (`WaringFourCubesConjecture`, `G(3) = 4`)**: every sufficiently
  large positive integer is a sum of at most four positive cubes.

This foundational module establishes:
1. The exact equivalence `isSumOfCubes_iff_atMostPosCubes` between sums of `s` nonnegative cubes
   and sums of at most `s` strictly positive cubes (and `1 ≤ r ≤ s` for `N ≥ 1`).
2. Maillet's local mod-9 obstruction `not_isSumOfSignedCubes_three_of_mod_nine` excluding three
   signed integer cubes for all `N ≡ 4, 5 (mod 9)`, yielding `waring_g3_lower_bound_four` (`G(3) ≥ 4`).
3. Multiplicative cube scaling `isSumOfCubes_mul_cube` and both modular residue-class and
   contiguous Dickson cube-ascent theorems (`dickson_modular_cube_ascent`, `dickson_cube_ascent`).
-/

set_option autoImplicit false

namespace TruthMines.WaringPositiveCubes

/-- `IsSumOfCubes s N` means `N` is a sum of `s` nonnegative integer cubes `x₀^3 + ⋯ + x_{s-1}^3`
(following the standard Waring–Siksek convention, equivalent for `N ≥ 1` to being a sum of between
`1` and `s` strictly positive cubes; see `isSumOfCubes_iff_atMostPosCubes`). -/
def IsSumOfCubes (s N : ℕ) : Prop :=
  ∃ x : Fin s → ℕ, (∑ i, (x i) ^ 3) = N

/-- `IsSumOfPosCubes r N` means `N` is a sum of `r` strictly positive integer cubes (`xᵢ ≥ 1`). -/
def IsSumOfPosCubes (r N : ℕ) : Prop :=
  ∃ x : Fin r → ℕ, (∀ i, 1 ≤ x i) ∧ (∑ i, (x i) ^ 3) = N

/-- `IsSumOfAtMostPosCubes s N` means `N` is a sum of `r ≤ s` strictly positive integer cubes. -/
def IsSumOfAtMostPosCubes (s N : ℕ) : Prop :=
  ∃ r ≤ s, IsSumOfPosCubes r N

/-- `IsSumOfSignedCubes s N` means `N ∈ ℤ` is a sum of `s` signed integer cubes (`xᵢ ∈ ℤ`). -/
def IsSumOfSignedCubes (s : ℕ) (N : ℤ) : Prop :=
  ∃ x : Fin s → ℤ, (∑ i, (x i) ^ 3) = N

/-- **Waring's Problem for Six Positive Cubes (`G(3) ≤ 6`)**:
There exists `N₀` such that every integer `N ≥ N₀` is a sum of at most six positive cubes. -/
def WaringSixCubesConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → IsSumOfCubes 6 N

/-- **Jacobi's 1851 Six-Cubes Conjecture (OEIS A018889)**:
Every integer `N > 8042` is a sum of at most six positive cubes. -/
def JacobiSixCubesConjecture : Prop :=
  ∀ N : ℕ, 8042 < N → IsSumOfCubes 6 N

/-- **Waring's Four-Cubes Conjecture (`G(3) = 4`)**:
Every sufficiently large positive integer is a sum of at most four positive cubes. -/
def WaringFourCubesConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → IsSumOfCubes 4 N

lemma isSumOfCubes_add_one {s N : ℕ} (h : IsSumOfCubes s N) (c : ℕ) :
    IsSumOfCubes (s + 1) (N + c ^ 3) := by
  rcases h with ⟨x, hx⟩
  refine ⟨Fin.cons c x, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

lemma isSumOfCubes_mono {s t N : ℕ} (hst : s ≤ t) (h : IsSumOfCubes s N) :
    IsSumOfCubes t N := by
  rcases Nat.exists_eq_add_of_le hst with ⟨d, rfl⟩
  clear hst
  induction d with
  | zero => simpa using h
  | succ d ih =>
      have := isSumOfCubes_add_one ih 0
      simpa [Nat.add_assoc] using this

/-- Exact equivalence between `s` nonnegative cubes and at most `s` strictly positive cubes. -/
theorem isSumOfCubes_iff_atMostPosCubes (s N : ℕ) :
    IsSumOfCubes s N ↔ IsSumOfAtMostPosCubes s N := by
  induction s generalizing N with
  | zero =>
      constructor
      · rintro ⟨x, hx⟩
        have hN0 : N = 0 := by simpa using hx.symm
        subst hN0
        exact ⟨0, le_rfl, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
      · rintro ⟨r, hr, x, _hpos, hx⟩
        have hr0 : r = 0 := by omega
        subst hr0
        have hN0 : N = 0 := by simpa using hx.symm
        subst hN0
        exact ⟨Fin.elim0, by simp⟩
  | succ s ih =>
      constructor
      · rintro ⟨x, hx⟩
        rw [Fin.sum_univ_succ] at hx
        have htail : IsSumOfCubes s (∑ i : Fin s, (x i.succ) ^ 3) := ⟨fun i => x i.succ, rfl⟩
        rcases (ih _).mp htail with ⟨r, hr, z, hz_pos, hz_sum⟩
        rcases eq_or_lt_of_le (Nat.zero_le (x 0)) with hx0 | hx0_pos
        · refine ⟨r, Nat.le_succ_of_le hr, z, hz_pos, ?_⟩
          rw [← hx0] at hx
          simpa [hz_sum] using hx
        · refine ⟨r + 1, Nat.succ_le_succ hr, Fin.cons (x 0) z, ?_, ?_⟩
          · intro j
            refine Fin.cases ?_ ?_ j
            · exact hx0_pos
            · intro j'; exact hz_pos j'
          · rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [hz_sum, hx]
      · rintro ⟨r, hr, x, hpos, hx⟩
        have hr_sum : IsSumOfCubes r N := ⟨x, hx⟩
        exact isSumOfCubes_mono hr hr_sum

/-- For `N ≥ 1`, `IsSumOfCubes s N` holds iff `N` is a sum of `1 ≤ r ≤ s` strictly positive cubes. -/
theorem isSumOfCubes_iff_pos_range {s N : ℕ} (hN : 1 ≤ N) :
    IsSumOfCubes s N ↔ ∃ r : ℕ, 1 ≤ r ∧ r ≤ s ∧ IsSumOfPosCubes r N := by
  rw [isSumOfCubes_iff_atMostPosCubes]
  constructor
  · rintro ⟨r, hr, x, hpos, hx⟩
    have hr1 : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      simp at hx
      omega
    exact ⟨r, hr1, hr, x, hpos, hx⟩
  · rintro ⟨r, _hr1, hr, hpos⟩
    exact ⟨r, hr, hpos⟩

/-- Every integer cube is congruent to `0`, `1`, or `8` modulo `9`. -/
lemma int_cube_mod_nine (z : ℤ) :
    z ^ 3 % 9 = 0 ∨ z ^ 3 % 9 = 1 ∨ z ^ 3 % 9 = 8 := by
  let q : ℤ := z / 3
  let r : ℤ := z % 3
  have hzr : z = 3 * q + r := by dsimp [q, r]; omega
  have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp [r]; omega
  have hcube : z ^ 3 = 9 * (3 * q ^ 3 + 3 * q ^ 2 * r + q * r ^ 2) + r ^ 3 := by
    rw [hzr]; ring
  rcases hrc with hr | hr | hr <;> rw [hr] at hcube
  · left; omega
  · right; left; omega
  · right; right; omega

/-- **Maillet's Mod-9 Obstruction for Three Signed Cubes (1895)**:
No integer `N ≡ 4` or `5 (mod 9)` can be written as a sum of three signed integer cubes
`x₀^3 + x₁^3 + x₂^3` (`xᵢ ∈ ℤ`). -/
theorem not_isSumOfSignedCubes_three_of_mod_nine {N : ℤ}
    (hN : N % 9 = 4 ∨ N % 9 = 5) :
    ¬ IsSumOfSignedCubes 3 N := by
  rintro ⟨x, hx⟩
  have hsum : (x 0) ^ 3 + (x 1) ^ 3 + (x 2) ^ 3 = N := by
    rw [Fin.sum_univ_three] at hx
    exact hx
  have h0 := int_cube_mod_nine (x 0)
  have h1 := int_cube_mod_nine (x 1)
  have h2 := int_cube_mod_nine (x 2)
  rcases h0 with c0 | c0 | c0 <;>
    rcases h1 with c1 | c1 | c1 <;>
    rcases h2 with c2 | c2 | c2 <;>
    omega

/-- No natural number `N ≡ 4` or `5 (mod 9)` is a sum of three nonnegative cubes. -/
theorem not_isSumOfCubes_three_of_mod_nine {N : ℕ}
    (hN : N % 9 = 4 ∨ N % 9 = 5) :
    ¬ IsSumOfCubes 3 N := by
  rintro ⟨x, hx⟩
  apply not_isSumOfSignedCubes_three_of_mod_nine (N := (N : ℤ)) (by omega)
  refine ⟨fun i => (x i : ℤ), ?_⟩
  rw [Fin.sum_univ_three] at hx ⊢
  dsimp
  exact_mod_cast hx

/-- **Unconditional Lower Bound `G(3) ≥ 4`**:
Arbitrarily large integers fail to be sums of at most three positive cubes. -/
theorem waring_g3_lower_bound_four (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ¬ IsSumOfCubes 3 N :=
  ⟨9 * N₀ + 4, by omega, not_isSumOfCubes_three_of_mod_nine (Or.inl (by omega))⟩

/-- Multiplicative scaling: if `u` is a sum of `s` cubes, so is `c^3 * u` for every `c : ℕ`. -/
theorem isSumOfCubes_mul_cube {s u : ℕ} (hu : IsSumOfCubes s u) (c : ℕ) :
    IsSumOfCubes s (c ^ 3 * u) := by
  rcases hu with ⟨x, hx⟩
  refine ⟨fun i => c * x i, ?_⟩
  calc
    (∑ i : Fin s, (c * x i) ^ 3) = ∑ i : Fin s, c ^ 3 * (x i) ^ 3 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = c ^ 3 * ∑ i : Fin s, (x i) ^ 3 := (Finset.mul_sum _ _ _).symm
    _ = c ^ 3 * u := by rw [hx]

private lemma le_of_lt_add_of_mod_eq {N U M : ℕ} (_hM : 1 ≤ M)
    (hmod : N % M = U % M) (hlt : N < U + M) : N ≤ U := by
  have hN := Nat.div_add_mod N M
  have hU := Nat.div_add_mod U M
  by_contra hgt
  have hdiv : U / M + 1 ≤ N / M := by
    by_contra hle
    have hq : N / M ≤ U / M := by omega
    have hm : M * (N / M) ≤ M * (U / M) := Nat.mul_le_mul_left M hq
    omega
  have hm2 : M * (U / M + 1) ≤ M * (N / M) := Nat.mul_le_mul_left M hdiv
  have hm3 : M * (U / M + 1) = M * (U / M) + M := by ring
  omega

/-- **Modular Residue-Class Dickson Cube-Ascent Theorem**:
If every `n ∈ [A, B]` with `n ≡ r₀ (mod M)` is a sum of `s` cubes, `c : ℕ → ℕ` satisfies
`(n + (c j)^3) % M = R → n % M = r₀` and `(B + (c j)^3) % M = R`, and consecutive cube shifts obey
`A + (c (j + 1))^3 ≤ B + (c j)^3 + M` for `k₀ ≤ j < K`, then every `N ∈ [A + (c k₀)^3, B + (c K)^3]`
with `N ≡ R (mod M)` is a sum of `s + 1` cubes. -/
theorem dickson_modular_cube_ascent {s M r₀ R A B : ℕ} (hM : 1 ≤ M)
    (c : ℕ → ℕ)
    (hbase : ∀ n : ℕ, A ≤ n → n ≤ B → n % M = r₀ → IsSumOfCubes s n)
    (hcong : ∀ j n : ℕ, (n + (c j) ^ 3) % M = R → n % M = r₀)
    (hB_mod : ∀ j : ℕ, (B + (c j) ^ 3) % M = R) :
    ∀ (k₀ K : ℕ), k₀ ≤ K →
      (∀ j : ℕ, k₀ ≤ j → j < K → A + (c (j + 1)) ^ 3 ≤ B + (c j) ^ 3 + M) →
      ∀ N : ℕ, A + (c k₀) ^ 3 ≤ N → N ≤ B + (c K) ^ 3 → N % M = R →
        IsSumOfCubes (s + 1) N := by
  intro k₀ K
  induction K with
  | zero =>
      intro hk₀ _hstep N hlo hhi hN_mod
      have hk0 : k₀ = 0 := by omega
      subst hk0
      let n : ℕ := N - (c 0) ^ 3
      have hn_add : n + (c 0) ^ 3 = N := by dsimp [n]; omega
      have hn_A : A ≤ n := by dsimp [n]; omega
      have hn_B : n ≤ B := by dsimp [n]; omega
      have hn_mod : n % M = r₀ := hcong 0 n (by rw [hn_add]; exact hN_mod)
      simpa [hn_add] using isSumOfCubes_add_one (hbase n hn_A hn_B hn_mod) (c 0)
  | succ K ih =>
      intro hk₀ hstep N hlo hhi hN_mod
      rcases eq_or_lt_of_le hk₀ with rfl | hk₀_lt
      · let n : ℕ := N - (c (K + 1)) ^ 3
        have hn_add : n + (c (K + 1)) ^ 3 = N := by dsimp [n]; omega
        have hn_A : A ≤ n := by dsimp [n]; omega
        have hn_B : n ≤ B := by dsimp [n]; omega
        have hn_mod : n % M = r₀ := hcong (K + 1) n (by rw [hn_add]; exact hN_mod)
        simpa [hn_add] using isSumOfCubes_add_one (hbase n hn_A hn_B hn_mod) (c (K + 1))
      · have hk₀_le_K : k₀ ≤ K := by omega
        rcases le_or_gt (A + (c (K + 1)) ^ 3) N with hge_top | hlt_top
        · let n : ℕ := N - (c (K + 1)) ^ 3
          have hn_add : n + (c (K + 1)) ^ 3 = N := by dsimp [n]; omega
          have hn_A : A ≤ n := by dsimp [n]; omega
          have hn_B : n ≤ B := by dsimp [n]; omega
          have hn_mod : n % M = r₀ := hcong (K + 1) n (by rw [hn_add]; exact hN_mod)
          simpa [hn_add] using isSumOfCubes_add_one (hbase n hn_A hn_B hn_mod) (c (K + 1))
        · have hgap := hstep K hk₀_le_K (Nat.lt_succ_self K)
          have hN_lt : N < (B + (c K) ^ 3) + M := by omega
          have hN_le : N ≤ B + (c K) ^ 3 :=
            le_of_lt_add_of_mod_eq hM (by rw [hN_mod, hB_mod K]) hN_lt
          exact ih hk₀_le_K (fun j hj1 hj2 => hstep j hj1 (Nat.lt_succ_of_lt hj2))
            N hlo hN_le hN_mod

/-- **Contiguous Dickson Cube-Ascent Theorem**:
If every `n ∈ [A, B]` is a sum of `s` cubes and `A + (j + 1)^3 ≤ B + j^3 + 1` for all
`k₀ ≤ j < K`, then every `N ∈ [A + k₀^3, B + K^3]` is a sum of `s + 1` cubes. -/
theorem dickson_cube_ascent {s A B k₀ K : ℕ} (hk₀ : k₀ ≤ K)
    (hbase : ∀ n : ℕ, A ≤ n → n ≤ B → IsSumOfCubes s n)
    (hstep : ∀ j : ℕ, k₀ ≤ j → j < K → A + (j + 1) ^ 3 ≤ B + j ^ 3 + 1) :
    ∀ N : ℕ, A + k₀ ^ 3 ≤ N → N ≤ B + K ^ 3 → IsSumOfCubes (s + 1) N := by
  intro N hlo hhi
  exact dickson_modular_cube_ascent (M := 1) (r₀ := 0) (R := 0) le_rfl (fun j => j)
    (fun n hA hB _ => hbase n hA hB)
    (fun _ n _ => Nat.mod_one n)
    (fun j => Nat.mod_one _)
    k₀ K hk₀ hstep N hlo hhi (Nat.mod_one N)

end TruthMines.WaringPositiveCubes
