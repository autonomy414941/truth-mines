import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Higher-Order and Step-2 Leapfrog Dickson Ascent & Exact 9-Class 24-Digit Six-Cube Ceilings

Single-cube contiguous Dickson ascent from Deshouillers–Hennecart–Landreau's five-cube table stalls
uniformly at the `M = 1 (mod 9)` bottleneck `227062667137579367113368` because `N ≡ 1 (mod 9)` is
pinned by the minimum five-cube residue class `U₀ = 11165677039638216`.

This module develops **variable-window and step-2 leapfrog modular Dickson ascent** together with
**two-cube paired `(u + v)^3 + (u - v)^3` quadratic-staircase ascent**, establishing:

1. **Master Variable-Window Modular Dickson Cube-Ascent (`dickson_variable_modular_cube_ascent`)**:
   allows both the cube shift `c i` and the base window `[A, B i]` to vary along an arbitrary
   residue-aligned trajectory, unifying unit-step triad ascent (`Δc = 1`, cost `3 j^2`) and
   **step-2 leapfrog ascent** (`Δc ∈ {1, 2}`, jumping across narrow residue classes at quadratic
   cost `6 j^2` instead of `9 j^2`).
2. **Two-Cube Paired Quadratic-Staircase Ascent (`dickson_two_cube_paired_staircase_ascent`)**:
   direct `s → s + 2` ascent along `(u + v)^3 + (u - v)^3 = 2 u^3 + 6 u v^2` (`0 ≤ v ≤ V_u ≤ u`)
   reaching `O(W^2)` from a single `s`-cube window of width `W`, together with the exact exponent
   comparison `(3/2)^2 = 9/4 > 2` (`cascaded_dickson_exponent_gt_paired`) explaining why two-stage
   cascaded ascent (`4 → 5 → 6`) strictly dominates single-stage paired ascent (`4 → 6`) asymptotically.
3. **Complete Exact 9-Class 24-Digit Six-Cube Ascent and Matching Sharpness
   (`deshouillers_exact_nine_class_six_cubes` and
   `deshouillers_exact_nine_class_first_miss_obstruction`)**:
   determines to the **exact integer** the maximal six-cube ascent ceiling `dhlExactSixCubeClassTop M`
   in **all nine residue classes `M ∈ {0, …, 8}` modulo `9`** from DHL's published tables—including
   the step-2 leapfrog breakthroughs on `M = 5` (`296872326959162779487174`) and `M = 7`
   (`296876786084781109297819`) and the `3.7×` `{5, 6, 7}`-triad breakthrough on `M = 6`
   (`839681745203017208417136`)—and proves universal `∀ k : ℕ` single-cube shift failure at the
   immediate next integer `dhlExactSixCubeClassTop M + 9` in every one of the nine classes.
-/

set_option autoImplicit false

namespace TruthMines.WaringCubesQuadraticAscent

/-- `IsSumOfCubes s N` means `N` is a sum of `s` nonnegative integer cubes `∑_{i < s} (x i)^3`. -/
def IsSumOfCubes (s N : ℕ) : Prop :=
  ∃ x : Fin s → ℕ, (∑ i, (x i) ^ 3) = N

/-- **Waring's Problem for Six Positive Cubes (`G(3) ≤ 6`)**. -/
def WaringSixCubesConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → IsSumOfCubes 6 N

/-- **Waring's Problem for Seven Positive Cubes (`G(3) ≤ 7`, Linnik 1943 / Watson 1951)**. -/
def WaringSevenCubesConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → IsSumOfCubes 7 N

lemma isSumOfCubes_add_one {s N : ℕ} (h : IsSumOfCubes s N) (c : ℕ) :
    IsSumOfCubes (s + 1) (N + c ^ 3) := by
  rcases h with ⟨x, hx⟩
  refine ⟨Fin.cons c x, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

lemma isSumOfCubes_add_two {s N : ℕ} (h : IsSumOfCubes s N) (c₁ c₂ : ℕ) :
    IsSumOfCubes (s + 2) (N + c₁ ^ 3 + c₂ ^ 3) := by
  simpa [Nat.add_assoc] using isSumOfCubes_add_one (isSumOfCubes_add_one h c₁) c₂

/-- Fundamental paired-cube quadratic identity in `ℕ`: for `v ≤ u`,
`(u + v)^3 + (u - v)^3 = 2 u^3 + 6 u v^2`. -/
theorem paired_cubes_eq_quadratic {u v : ℕ} (hvu : v ≤ u) :
    (u + v) ^ 3 + (u - v) ^ 3 = 2 * u ^ 3 + 6 * u * v ^ 2 := by
  zify [hvu]
  ring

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

/-! ## 1. Master Variable-Window Modular Dickson Cube-Ascent -/

/-- **Variable-Window Modular Dickson Cube-Ascent Theorem**:
Along any shift sequence `c : ℕ → ℕ` and step-dependent upper-bound sequence `B : ℕ → ℕ` such that
`(B i + (c i)^3) % M = R`, every `n ∈ [A, B i]` with `(n + (c i)^3) % M = R` is a sum of `s` cubes,
and consecutive shifted windows overlap modulo `M` (`A + (c (i + 1))^3 ≤ B i + (c i)^3 + M`), every
`N ∈ [A + (c 0)^3, B K + (c K)^3]` with `N % M = R` is a sum of `s + 1` cubes. -/
theorem dickson_variable_modular_cube_ascent {s M R A : ℕ} (hM : 1 ≤ M)
    (c B : ℕ → ℕ)
    (hbase : ∀ i n : ℕ, A ≤ n → n ≤ B i → (n + (c i) ^ 3) % M = R → IsSumOfCubes s n)
    (hB_mod : ∀ i : ℕ, (B i + (c i) ^ 3) % M = R) :
    ∀ K : ℕ,
      (∀ i < K, A + (c (i + 1)) ^ 3 ≤ B i + (c i) ^ 3 + M) →
      ∀ N : ℕ, A + (c 0) ^ 3 ≤ N → N ≤ B K + (c K) ^ 3 → N % M = R →
        IsSumOfCubes (s + 1) N
  | 0, _hstep, N, hlo, hhi, hN_mod => by
      let n : ℕ := N - (c 0) ^ 3
      have hn_add : n + (c 0) ^ 3 = N := by dsimp [n]; omega
      have hn_A : A ≤ n := by dsimp [n]; omega
      have hn_B : n ≤ B 0 := by dsimp [n]; omega
      have hn_mod : (n + (c 0) ^ 3) % M = R := by rw [hn_add]; exact hN_mod
      simpa [hn_add] using isSumOfCubes_add_one (hbase 0 n hn_A hn_B hn_mod) (c 0)
  | K + 1, hstep, N, hlo, hhi, hN_mod => by
      rcases le_or_gt (A + (c (K + 1)) ^ 3) N with hge_top | hlt_top
      · let n : ℕ := N - (c (K + 1)) ^ 3
        have hn_add : n + (c (K + 1)) ^ 3 = N := by dsimp [n]; omega
        have hn_A : A ≤ n := by dsimp [n]; omega
        have hn_B : n ≤ B (K + 1) := by dsimp [n]; omega
        have hn_mod : (n + (c (K + 1)) ^ 3) % M = R := by rw [hn_add]; exact hN_mod
        simpa [hn_add] using isSumOfCubes_add_one (hbase (K + 1) n hn_A hn_B hn_mod) (c (K + 1))
      · have hgap := hstep K (Nat.lt_succ_self K)
        have hN_lt : N < (B K + (c K) ^ 3) + M := by omega
        have hN_le : N ≤ B K + (c K) ^ 3 :=
          le_of_lt_add_of_mod_eq hM (by rw [hN_mod, hB_mod K]) hN_lt
        exact dickson_variable_modular_cube_ascent hM c B hbase hB_mod K
          (fun i hi => hstep i (Nat.lt_succ_of_lt hi)) N hlo hN_le hN_mod

/-! ## 2. Two-Cube Paired `(u + v)^3 + (u - v)^3` Quadratic-Staircase Ascent -/

/-- Intra-row paired quadratic ascent for fixed half-sum `u`: if `[A, B]` is covered by `s` cubes
and `A + 6 u (2 v + 1) ≤ B + 1` for all `v < V` with `V ≤ u`, then every
`N ∈ [A + 2 u^3, B + 2 u^3 + 6 u V^2]` is a sum of `s + 2` cubes. -/
theorem dickson_two_cube_paired_row_ascent {s A B u V : ℕ}
    (hVu : V ≤ u)
    (hbase : ∀ n : ℕ, A ≤ n → n ≤ B → IsSumOfCubes s n)
    (hrow : ∀ v < V, A + 6 * u * (2 * v + 1) ≤ B + 1) :
    ∀ N : ℕ, A + 2 * u ^ 3 ≤ N → N ≤ B + 2 * u ^ 3 + 6 * u * V ^ 2 →
      IsSumOfCubes (s + 2) N := by
  induction V with
  | zero =>
      intro N hlo hhi
      simp only [sq, mul_zero, add_zero] at hhi
      let n : ℕ := N - 2 * u ^ 3
      have hn_add : n + u ^ 3 + u ^ 3 = N := by dsimp [n]; ring_nf; omega
      have hn_A : A ≤ n := by dsimp [n]; omega
      have hn_B : n ≤ B := by dsimp [n]; omega
      simpa [hn_add] using isSumOfCubes_add_two (hbase n hn_A hn_B) u u
  | succ V ih =>
      intro N hlo hhi
      rcases le_or_gt (A + 2 * u ^ 3 + 6 * u * (V + 1) ^ 2) N with htop | hlow
      · let shift := 2 * u ^ 3 + 6 * u * (V + 1) ^ 2
        let n : ℕ := N - shift
        have hpair : (u + (V + 1)) ^ 3 + (u - (V + 1)) ^ 3 = shift :=
          paired_cubes_eq_quadratic hVu
        have hn_add : n + (u + (V + 1)) ^ 3 + (u - (V + 1)) ^ 3 = N := by
          rw [Nat.add_assoc, hpair]; dsimp [n, shift]; omega
        have hn_A : A ≤ n := by dsimp [n, shift]; omega
        have hn_B : n ≤ B := by dsimp [n, shift]; omega
        simpa [hn_add] using
          isSumOfCubes_add_two (hbase n hn_A hn_B) (u + (V + 1)) (u - (V + 1))
      · have hstepV := hrow V (Nat.lt_succ_self V)
        have hsq : 6 * u * (V + 1) ^ 2 = 6 * u * V ^ 2 + 6 * u * (2 * V + 1) := by ring
        have hN_le : N ≤ B + 2 * u ^ 3 + 6 * u * V ^ 2 := by omega
        exact ih (Nat.le_of_succ_le hVu)
          (fun v hv => hrow v (Nat.lt_succ_of_lt hv)) N hlo hN_le

/-- **Two-Cube Paired Quadratic-Staircase Dickson Ascent (`s → s + 2`)**:
Stitching consecutive half-sum rows `u ∈ [u₀, U]` with row heights `V : ℕ → ℕ` (`V u ≤ u`),
intra-row step bound `A + 6 u (2 v + 1) ≤ B + 1` (`v < V u`), and inter-row overlap
`A + 2 (u + 1)^3 ≤ B + 2 u^3 + 6 u (V u)^2 + 1` covers the full interval
`[A + 2 u₀^3, B + 2 U^3 + 6 U (V U)^2]` in `s + 2` cubes. -/
theorem dickson_two_cube_paired_staircase_ascent {s A B u₀ U : ℕ}
    (hu₀ : u₀ ≤ U) (V : ℕ → ℕ)
    (hVu : ∀ u : ℕ, u₀ ≤ u → u ≤ U → V u ≤ u)
    (hbase : ∀ n : ℕ, A ≤ n → n ≤ B → IsSumOfCubes s n)
    (hrow : ∀ u : ℕ, u₀ ≤ u → u ≤ U → ∀ v < V u, A + 6 * u * (2 * v + 1) ≤ B + 1)
    (hjoin : ∀ u : ℕ, u₀ ≤ u → u < U →
      A + 2 * (u + 1) ^ 3 ≤ B + 2 * u ^ 3 + 6 * u * (V u) ^ 2 + 1) :
    ∀ N : ℕ, A + 2 * u₀ ^ 3 ≤ N → N ≤ B + 2 * U ^ 3 + 6 * U * (V U) ^ 2 →
      IsSumOfCubes (s + 2) N := by
  induction U with
  | zero =>
      have h0 : u₀ = 0 := by omega
      subst h0
      exact dickson_two_cube_paired_row_ascent (hVu 0 le_rfl le_rfl) hbase (hrow 0 le_rfl le_rfl)
  | succ U ih =>
      rcases eq_or_lt_of_le hu₀ with rfl | hlt
      · exact dickson_two_cube_paired_row_ascent (hVu (U + 1) le_rfl le_rfl) hbase
          (hrow (U + 1) le_rfl le_rfl)
      · intro N hlo hhi
        rcases le_or_gt (A + 2 * (U + 1) ^ 3) N with htop | hlow
        · exact dickson_two_cube_paired_row_ascent
            (hVu (U + 1) (Nat.le_of_lt hlt) le_rfl) hbase
            (hrow (U + 1) (Nat.le_of_lt hlt) le_rfl) N htop hhi
        · have hj := hjoin U (by omega) (Nat.lt_succ_self U)
          exact ih (by omega)
            (fun u h1 h2 => hVu u h1 (Nat.le_succ_of_le h2))
            (fun u h1 h2 => hrow u h1 (Nat.le_succ_of_le h2))
            (fun u h1 h2 => hjoin u h1 (Nat.lt_succ_of_lt h2))
            N hlo (by omega)

/-- Exact asymptotic exponent dominance of two-stage cascaded Dickson ascent (`(3/2)^2 = 9/4`) over
single-stage two-cube paired quadratic-staircase ascent (`2`), with margin `1/4`. -/
theorem cascaded_dickson_exponent_gt_paired :
    ((3 / 2 : ℚ) ^ 2 - (2 : ℚ) = (1 / 4 : ℚ)) ∧ (2 : ℚ) < (3 / 2 : ℚ) ^ 2 := by
  norm_num

/-! ## 3. Complete Exact 9-Class 24-Digit Six-Cube Ceilings and Step-2 Leapfrog Ascent -/

/-- Exact 9-class five-cube upper-bound table `U_R` (`R = n % 9`) reached from
Deshouillers–Hennecart–Landreau's published four-cube intervals (*Math. Comp.* 69 (2000), §4). -/
def dhlFiveCubeUpper : ℕ → ℕ
  | 0 => 11165677039638216
  | 1 => 11165826905104843
  | 2 => 12510156058101614
  | 3 => 12510317724343995
  | 4 => 12510479391979216
  | 5 => 26701215513930455
  | 6 => 26701483513350102
  | 7 => 26701751514563071
  | _ => 11165976771912512

/-- Exact maximal 24-digit six-cube ceiling `T_M` in each residue class `M = N % 9 ∈ {0, …, 8}`
achievable by single-cube shift from `dhlFiveCubeUpper` (incorporating step-2 leapfrog ascent on
`M = 5, 7, 8` and `{5, 6, 7}`-triad ascent on `M = 6`). -/
def dhlExactSixCubeClassTop : ℕ → ℕ
  | 0 => 227062689468934268168712
  | 1 => 227062667137579367113360
  | 2 => 227067256261927274307968
  | 3 => 269285041995069798685614
  | 4 => 269290258764004305715288
  | 5 => 296872326959162779487174
  | 6 => 839681745203017208417136
  | 7 => 296876786084781109297819
  | _ => 227071834282130306772887

/-- Published four- and five-cube verification hypotheses of Deshouillers, Hennecart, and Landreau
(*Math. Comp.* 69 (2000), 421–439, §4). -/
structure DeshouillersPublishedTables : Prop where
  four_mod9_zero :
    ∀ n : ℕ, 400000005 ≤ n → n ≤ 450000000000 → n % 9 = 0 → IsSumOfCubes 4 n
  four_mod9_three :
    ∀ n : ℕ, 45000000003 ≤ n → n ≤ 529999999995 → n % 9 = 3 → IsSumOfCubes 4 n
  four_mod9_six :
    ∀ n : ℕ, 76000000002 ≤ n → n ≤ 879999999999 → n % 9 = 6 → IsSumOfCubes 4 n
  five_base :
    ∀ n : ℕ, 1290741 ≤ n → n ≤ 10000000000000000 → IsSumOfCubes 5 n

private lemma dhl_four_to_five_class {r₀ δ R A B K : ℕ}
    (hr₀ : r₀ = 0 ∨ r₀ = 3 ∨ r₀ = 6) (hδ : δ = 0 ∨ δ = 1 ∨ δ = 2)
    (hB_mod0 : B % 9 = r₀) (hR : (r₀ + δ ^ 3) % 9 = R)
    (hK_lo : 33333 ≤ K)
    (hstep_max :
      A + (81 * ((K - 1) * (K - 1)) + (81 + 54 * δ) * (K - 1) +
        (27 + 27 * δ + 9 * δ ^ 2)) ≤ B + 9)
    (hentry : A + (3 * 33333 + δ) ^ 3 ≤ 10000000000000000)
    (hbase4 : ∀ n : ℕ, A ≤ n → n ≤ B → n % 9 = r₀ → IsSumOfCubes 4 n)
    (hbase5 : ∀ n : ℕ, 1290741 ≤ n → n ≤ 10000000000000000 → IsSumOfCubes 5 n) :
    ∀ N : ℕ, 1290741 ≤ N → N ≤ B + (3 * K + δ) ^ 3 → N % 9 = R → IsSumOfCubes 5 N := by
  intro N hN_lo hN_hi hN_mod
  rcases le_or_gt N 10000000000000000 with hle | hgt
  · exact hbase5 N hN_lo hle
  · let c : ℕ → ℕ := fun i => 3 * (33333 + i) + δ
    have hcK : c (K - 33333) = 3 * K + δ := by dsimp [c]; omega
    have hasc := dickson_variable_modular_cube_ascent (s := 4) (M := 9) (R := R) (A := A)
      (by norm_num) c (fun _ => B)
      (fun i n hA hB hmod => by
        refine hbase4 n hA hB ?_
        let j := 33333 + i
        have hcube : (3 * j + δ) ^ 3 = 9 * (3 * j ^ 3 + 3 * j ^ 2 * δ + j * δ ^ 2) + δ ^ 3 := by
          ring
        change (n + (3 * j + δ) ^ 3) % 9 = R at hmod
        rw [hcube] at hmod
        rcases hr₀ with rfl | rfl | rfl <;> rcases hδ with rfl | rfl | rfl <;> omega)
      (fun i => by
        let j := 33333 + i
        have hcube : (3 * j + δ) ^ 3 = 9 * (3 * j ^ 3 + 3 * j ^ 2 * δ + j * δ ^ 2) + δ ^ 3 := by
          ring
        change (B + (3 * j + δ) ^ 3) % 9 = R
        rw [hcube]
        rcases hr₀ with rfl | rfl | rfl <;> rcases hδ with rfl | rfl | rfl <;> omega)
      (K - 33333)
      (fun i hi => by
        let j := 33333 + i
        have hj_le : j ≤ K - 1 := by dsimp [j]; omega
        have hj2 : j * j ≤ (K - 1) * (K - 1) := Nat.mul_le_mul hj_le hj_le
        have hj1 : (81 + 54 * δ) * j ≤ (81 + 54 * δ) * (K - 1) :=
          Nat.mul_le_mul_left _ hj_le
        have hid :
            (3 * (j + 1) + δ) ^ 3 =
              (3 * j + δ) ^ 3 +
                (81 * (j * j) + (81 + 54 * δ) * j + (27 + 27 * δ + 9 * δ ^ 2)) := by
          ring
        have hc1 : c (i + 1) = 3 * (j + 1) + δ := by dsimp [c, j]; omega
        have hc0 : c i = 3 * j + δ := rfl
        rw [hc1, hc0, hid]
        omega)
    have hc0 : c 0 = 3 * 33333 + δ := by dsimp [c]
    rw [hcK, hc0] at hasc
    exact hasc N (by omega) hN_hi hN_mod

theorem deshouillers_five_cubes_all_nine_classes (h : DeshouillersPublishedTables) :
    ∀ N : ℕ, 1290741 ≤ N → N ≤ dhlFiveCubeUpper (N % 9) → IsSumOfCubes 5 N := by
  intro N hlo hhi
  have hmod :
      N % 9 = 0 ∨ N % 9 = 1 ∨ N % 9 = 2 ∨ N % 9 = 3 ∨ N % 9 = 4 ∨
      N % 9 = 5 ∨ N % 9 = 6 ∨ N % 9 = 7 ∨ N % 9 = 8 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · rw [h0] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_four_to_five_class (r₀ := 0) (δ := 0) (R := 0) (A := 400000005) (B := 450000000000)
      (K := 74502) (Or.inl rfl) (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h.four_mod9_zero h.five_base N hlo (by norm_num; exact hhi) h0
  · rw [h1] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_four_to_five_class (r₀ := 0) (δ := 1) (R := 1) (A := 400000005) (B := 450000000000)
      (K := 74502) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h.four_mod9_zero h.five_base N hlo (by norm_num; exact hhi) h1
  · rw [h2] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_four_to_five_class (r₀ := 3) (δ := 2) (R := 2) (A := 45000000003) (B := 529999999995)
      (K := 77379) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_three h.five_base
      N hlo (by norm_num; exact hhi) h2
  · rw [h3] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_four_to_five_class (r₀ := 3) (δ := 0) (R := 3) (A := 45000000003) (B := 529999999995)
      (K := 77380) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_three h.five_base
      N hlo (by norm_num; exact hhi) h3
  · rw [h4] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_four_to_five_class (r₀ := 3) (δ := 1) (R := 4) (A := 45000000003) (B := 529999999995)
      (K := 77380) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_three h.five_base
      N hlo (by norm_num; exact hhi) h4
  · rw [h5] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_four_to_five_class (r₀ := 6) (δ := 2) (R := 5) (A := 76000000002) (B := 879999999999)
      (K := 99628) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_six h.five_base
      N hlo (by norm_num; exact hhi) h5
  · rw [h6] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_four_to_five_class (r₀ := 6) (δ := 0) (R := 6) (A := 76000000002) (B := 879999999999)
      (K := 99629) (Or.inr (Or.inr rfl)) (Or.inl rfl) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_six h.five_base
      N hlo (by norm_num; exact hhi) h6
  · rw [h7] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_four_to_five_class (r₀ := 6) (δ := 1) (R := 7) (A := 76000000002) (B := 879999999999)
      (K := 99629) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.four_mod9_six h.five_base
      N hlo (by norm_num; exact hhi) h7
  · rw [h8] at hhi; dsimp [dhlFiveCubeUpper] at hhi
    exact dhl_four_to_five_class (r₀ := 0) (δ := 2) (R := 8) (A := 400000005) (B := 450000000000)
      (K := 74502) (Or.inl rfl) (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h.four_mod9_zero h.five_base N hlo (by norm_num; exact hhi) h8

/-- Residual mod-9 class `(M - c^3) mod 9` for `M < 9` as a function of `c % 3`. -/
def triadRem9 (M c : ℕ) : ℕ :=
  if c % 3 = 0 then M
  else if c % 3 = 1 then (M + 8) % 9
  else (M + 1) % 9

private lemma triadRem9_mod0 (M c : ℕ) (h : c % 3 = 0) : triadRem9 M c = M := by
  simp [triadRem9, h]

private lemma triadRem9_mod1 (M c : ℕ) (h : c % 3 = 1) : triadRem9 M c = (M + 8) % 9 := by
  simp [triadRem9, h]

private lemma triadRem9_mod2 (M c : ℕ) (h : c % 3 = 2) : triadRem9 M c = (M + 1) % 9 := by
  simp [triadRem9, h]

private lemma triadRem9_spec {M n c : ℕ} (hM : M < 9) (h : (n + c ^ 3) % 9 = M) :
    n % 9 = triadRem9 M c := by
  have hc : c = 3 * (c / 3) + c % 3 := (Nat.div_add_mod c 3).symm
  have hr : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · rw [triadRem9_mod0 M c hr0]
    have hcube : c ^ 3 = 9 * (3 * (c / 3) ^ 3) := by
      (conv_lhs => rw [hc, hr0]); ring
    rw [hcube] at h; omega
  · rw [triadRem9_mod1 M c hr1]
    have hcube : c ^ 3 = 9 * (3 * (c / 3) ^ 3 + 3 * (c / 3) ^ 2 + (c / 3)) + 1 := by
      (conv_lhs => rw [hc, hr1]); ring
    rw [hcube] at h; omega
  · rw [triadRem9_mod2 M c hr2]
    have hcube : c ^ 3 = 9 * (3 * (c / 3) ^ 3 + 6 * (c / 3) ^ 2 + 4 * (c / 3)) + 8 := by
      (conv_lhs => rw [hc, hr2]); ring
    rw [hcube] at h; omega

private lemma dhlFiveCubeUpper_mod9 (r : ℕ) (hr : r < 9) :
    dhlFiveCubeUpper r % 9 = r := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [dhlFiveCubeUpper]

private lemma dhlFiveCubeUpper_triad_mod9 {M : ℕ} (hM : M < 9) (c : ℕ) :
    (dhlFiveCubeUpper (triadRem9 M c) + c ^ 3) % 9 = M := by
  have htr_lt : triadRem9 M c < 9 := by
    dsimp [triadRem9]; split_ifs <;> omega
  have hu := dhlFiveCubeUpper_mod9 (triadRem9 M c) htr_lt
  have hc : c = 3 * (c / 3) + c % 3 := (Nat.div_add_mod c 3).symm
  have hr : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · rw [triadRem9_mod0 M c hr0] at hu ⊢
    have hcube : c ^ 3 = 9 * (3 * (c / 3) ^ 3) := by
      (conv_lhs => rw [hc, hr0]); ring
    rw [hcube]; omega
  · rw [triadRem9_mod1 M c hr1] at hu ⊢
    have hcube : c ^ 3 = 9 * (3 * (c / 3) ^ 3 + 3 * (c / 3) ^ 2 + (c / 3)) + 1 := by
      (conv_lhs => rw [hc, hr1]); ring
    rw [hcube]; omega
  · rw [triadRem9_mod2 M c hr2] at hu ⊢
    have hcube : c ^ 3 = 9 * (3 * (c / 3) ^ 3 + 6 * (c / 3) ^ 2 + 4 * (c / 3)) + 8 := by
      (conv_lhs => rw [hc, hr2]); ring
    rw [hcube]; omega

/-- Unit-step triad ascent helper covering `[1290741, dhlFiveCubeUpper (triadRem9 M K) + K^3]`
in residue class `M < 9`. -/
private lemma dhl_unit_triad_six_cubes (h : DeshouillersPublishedTables)
    {M K m₀ m₁ m₂ : ℕ} (hM : M < 9)
    (hm₀ : ∀ i < K, i % 3 = 0 → i ≤ m₀)
    (hm₁ : ∀ i < K, i % 3 = 1 → i ≤ m₁)
    (hm₂ : ∀ i < K, i % 3 = 2 → i ≤ m₂)
    (hb₀ : 1290741 + (3 * (m₀ * m₀) + 3 * m₀ + 1) ≤ dhlFiveCubeUpper M + 9)
    (hb₁ : 1290741 + (3 * (m₁ * m₁) + 3 * m₁ + 1) ≤ dhlFiveCubeUpper ((M + 8) % 9) + 9)
    (hb₂ : 1290741 + (3 * (m₂ * m₂) + 3 * m₂ + 1) ≤ dhlFiveCubeUpper ((M + 1) % 9) + 9) :
    ∀ N : ℕ, 1290741 ≤ N → N ≤ dhlFiveCubeUpper (triadRem9 M K) + K ^ 3 →
      N % 9 = M → IsSumOfCubes 6 N := by
  have hasc := dickson_variable_modular_cube_ascent (s := 5) (M := 9) (R := M) (A := 1290741)
    (by norm_num) (fun i => i) (fun i => dhlFiveCubeUpper (triadRem9 M i))
    (fun i n hA hB hmod => by
      have hn_rem := triadRem9_spec hM hmod
      rw [← hn_rem] at hB
      exact deshouillers_five_cubes_all_nine_classes h n hA hB)
    (fun i => dhlFiveCubeUpper_triad_mod9 hM i)
    K
    (fun i hi => by
      have hid : (i + 1) ^ 3 = i ^ 3 + (3 * (i * i) + 3 * i + 1) := by ring
      rw [hid]
      have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases h3 with hr0 | hr1 | hr2
      · have hle := hm₀ i hi hr0
        have hsq : i * i ≤ m₀ * m₀ := Nat.mul_le_mul hle hle
        rw [triadRem9_mod0 M i hr0]; omega
      · have hle := hm₁ i hi hr1
        have hsq : i * i ≤ m₁ * m₁ := Nat.mul_le_mul hle hle
        rw [triadRem9_mod1 M i hr1]; omega
      · have hle := hm₂ i hi hr2
        have hsq : i * i ≤ m₂ * m₂ := Nat.mul_le_mul hle hle
        rw [triadRem9_mod2 M i hr2]; omega)
  intro N hlo hhi hmod
  exact hasc N (by simpa using hlo) hhi hmod

/-- Step-2 leapfrog sequence Type A: `0, 1, 3, 4, 6, 7, …` (`leapA i = 3 * (i / 2) + i % 2`),
skipping `c ≡ 2 (mod 3)` across narrow residue windows. -/
def leapA (i : ℕ) : ℕ :=
  3 * (i / 2) + i % 2

/-- Step-2 leapfrog sequence Type B: `0, 2, 3, 5, 6, 8, …` (`leapB i = 3 * (i / 2) + 2 * (i % 2)`),
skipping `c ≡ 1 (mod 3)` across narrow residue windows. -/
def leapB (i : ℕ) : ℕ :=
  3 * (i / 2) + 2 * (i % 2)

private lemma dhl_leapfrogA_six_cubes (h : DeshouillersPublishedTables)
    {M K me mo : ℕ} (hM : M < 9)
    (hme : ∀ i < K, i % 2 = 0 → leapA i ≤ me)
    (hmo : ∀ i < K, i % 2 = 1 → leapA i ≤ mo)
    (hbe : 1290741 + (3 * (me * me) + 3 * me + 1) ≤ dhlFiveCubeUpper M + 9)
    (hbo : 1290741 + (6 * (mo * mo) + 12 * mo + 8) ≤ dhlFiveCubeUpper ((M + 8) % 9) + 9) :
    ∀ N : ℕ, 1290741 ≤ N →
      N ≤ dhlFiveCubeUpper (triadRem9 M (leapA K)) + (leapA K) ^ 3 →
      N % 9 = M → IsSumOfCubes 6 N := by
  have hasc := dickson_variable_modular_cube_ascent (s := 5) (M := 9) (R := M) (A := 1290741)
    (by norm_num) leapA (fun i => dhlFiveCubeUpper (triadRem9 M (leapA i)))
    (fun i n hA hB hmod => by
      have hn_rem := triadRem9_spec hM hmod
      rw [← hn_rem] at hB
      exact deshouillers_five_cubes_all_nine_classes h n hA hB)
    (fun i => dhlFiveCubeUpper_triad_mod9 hM (leapA i))
    K
    (fun i hi => by
      rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
      · have hle := hme i hi hev
        have hstep1 : leapA (i + 1) = leapA i + 1 := by dsimp [leapA]; omega
        have hmod3 : (leapA i) % 3 = 0 := by dsimp [leapA]; omega
        have hsq : leapA i * leapA i ≤ me * me := Nat.mul_le_mul hle hle
        have hid : (leapA i + 1) ^ 3 = (leapA i) ^ 3 + (3 * (leapA i * leapA i) + 3 * leapA i + 1) := by
          ring
        rw [hstep1, hid, triadRem9_mod0 M (leapA i) hmod3]; omega
      · have hle := hmo i hi hodd
        have hstep2 : leapA (i + 1) = leapA i + 2 := by dsimp [leapA]; omega
        have hmod3 : (leapA i) % 3 = 1 := by dsimp [leapA]; omega
        have hsq : leapA i * leapA i ≤ mo * mo := Nat.mul_le_mul hle hle
        have hid : (leapA i + 2) ^ 3 = (leapA i) ^ 3 + (6 * (leapA i * leapA i) + 12 * leapA i + 8) := by
          ring
        rw [hstep2, hid, triadRem9_mod1 M (leapA i) hmod3]; omega)
  have hc0 : leapA 0 = 0 := rfl
  intro N hlo hhi hmod
  exact hasc N (by rw [hc0]; simpa using hlo) hhi hmod

private lemma dhl_leapfrogB_six_cubes (h : DeshouillersPublishedTables)
    {M K me mo : ℕ} (hM : M < 9)
    (hme : ∀ i < K, i % 2 = 0 → leapB i ≤ me)
    (hmo : ∀ i < K, i % 2 = 1 → leapB i ≤ mo)
    (hbe : 1290741 + (6 * (me * me) + 12 * me + 8) ≤ dhlFiveCubeUpper M + 9)
    (hbo : 1290741 + (3 * (mo * mo) + 3 * mo + 1) ≤ dhlFiveCubeUpper ((M + 1) % 9) + 9) :
    ∀ N : ℕ, 1290741 ≤ N →
      N ≤ dhlFiveCubeUpper (triadRem9 M (leapB K)) + (leapB K) ^ 3 →
      N % 9 = M → IsSumOfCubes 6 N := by
  have hasc := dickson_variable_modular_cube_ascent (s := 5) (M := 9) (R := M) (A := 1290741)
    (by norm_num) leapB (fun i => dhlFiveCubeUpper (triadRem9 M (leapB i)))
    (fun i n hA hB hmod => by
      have hn_rem := triadRem9_spec hM hmod
      rw [← hn_rem] at hB
      exact deshouillers_five_cubes_all_nine_classes h n hA hB)
    (fun i => dhlFiveCubeUpper_triad_mod9 hM (leapB i))
    K
    (fun i hi => by
      rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
      · have hle := hme i hi hev
        have hstep2 : leapB (i + 1) = leapB i + 2 := by dsimp [leapB]; omega
        have hmod3 : (leapB i) % 3 = 0 := by dsimp [leapB]; omega
        have hsq : leapB i * leapB i ≤ me * me := Nat.mul_le_mul hle hle
        have hid : (leapB i + 2) ^ 3 = (leapB i) ^ 3 + (6 * (leapB i * leapB i) + 12 * leapB i + 8) := by
          ring
        rw [hstep2, hid, triadRem9_mod0 M (leapB i) hmod3]; omega
      · have hle := hmo i hi hodd
        have hstep1 : leapB (i + 1) = leapB i + 1 := by dsimp [leapB]; omega
        have hmod3 : (leapB i) % 3 = 2 := by dsimp [leapB]; omega
        have hsq : leapB i * leapB i ≤ mo * mo := Nat.mul_le_mul hle hle
        have hid : (leapB i + 1) ^ 3 = (leapB i) ^ 3 + (3 * (leapB i * leapB i) + 3 * leapB i + 1) := by
          ring
        rw [hstep1, hid, triadRem9_mod2 M (leapB i) hmod3]; omega)
  have hc0 : leapB 0 = 0 := rfl
  intro N hlo hhi hmod
  exact hasc N (by rw [hc0]; simpa using hlo) hhi hmod

/-- **Complete Exact 9-Class 24-Digit Six-Cube Ascent Theorem**:
From `DeshouillersPublishedTables`, every integer
`N ∈ [1290741, dhlExactSixCubeClassTop (N % 9)]` across all nine residue classes `N % 9 ∈ {0, …, 8}`
is a sum of at most six positive cubes—reaching `296872326959162779487174` (`M = 5`) and
`296876786084781109297819` (`M = 7`) via step-2 leapfrog ascent, and
`839681745203017208417136` (`M = 6`, `8.3968 × 10^23`) via `{5, 6, 7}`-triad ascent. -/
theorem deshouillers_exact_nine_class_six_cubes (h : DeshouillersPublishedTables) :
    ∀ N : ℕ, 1290741 ≤ N → N ≤ dhlExactSixCubeClassTop (N % 9) → IsSumOfCubes 6 N := by
  intro N hlo hhi
  have hmod :
      N % 9 = 0 ∨ N % 9 = 1 ∨ N % 9 = 2 ∨ N % 9 = 3 ∨ N % 9 = 4 ∨
      N % 9 = 5 ∨ N % 9 = 6 ∨ N % 9 = 7 ∨ N % 9 = 8 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · rw [h0] at hhi; dsimp [dhlExactSixCubeClassTop] at hhi
    exact dhl_unit_triad_six_cubes h (M := 0) (K := 61007316)
      (m₀ := 61007313) (m₁ := 61007314) (m₂ := 61007315) (by norm_num)
      (by omega) (by omega) (by omega)
      (by norm_num [dhlFiveCubeUpper]) (by norm_num [dhlFiveCubeUpper])
      (by norm_num [dhlFiveCubeUpper])
      N hlo (by norm_num [triadRem9, dhlFiveCubeUpper]; exact hhi) h0
  · rw [h1] at hhi; dsimp [dhlExactSixCubeClassTop] at hhi
    exact dhl_unit_triad_six_cubes h (M := 1) (K := 61007314)
      (m₀ := 61007313) (m₁ := 61007311) (m₂ := 61007312) (by norm_num)
      (by omega) (by omega) (by omega)
      (by norm_num [dhlFiveCubeUpper]) (by norm_num [dhlFiveCubeUpper])
      (by norm_num [dhlFiveCubeUpper])
      N hlo (by norm_num [triadRem9, dhlFiveCubeUpper]; exact hhi) h1
  · rw [h2] at hhi; dsimp [dhlExactSixCubeClassTop] at hhi
    exact dhl_unit_triad_six_cubes h (M := 2) (K := 61007725)
      (m₀ := 61007724) (m₁ := 61007722) (m₂ := 61007723) (by norm_num)
      (by omega) (by omega) (by omega)
      (by norm_num [dhlFiveCubeUpper]) (by norm_num [dhlFiveCubeUpper])
      (by norm_num [dhlFiveCubeUpper])
      N hlo (by norm_num [triadRem9, dhlFiveCubeUpper]; exact hhi) h2
  · rw [h3] at hhi; dsimp [dhlExactSixCubeClassTop] at hhi
    exact dhl_unit_triad_six_cubes h (M := 3) (K := 64575940)
      (m₀ := 64575939) (m₁ := 64575937) (m₂ := 64575938) (by norm_num)
      (by omega) (by omega) (by omega)
      (by norm_num [dhlFiveCubeUpper]) (by norm_num [dhlFiveCubeUpper])
      (by norm_num [dhlFiveCubeUpper])
      N hlo (by norm_num [triadRem9, dhlFiveCubeUpper]; exact hhi) h3
  · rw [h4] at hhi; dsimp [dhlExactSixCubeClassTop] at hhi
    exact dhl_unit_triad_six_cubes h (M := 4) (K := 64576357)
      (m₀ := 64576356) (m₁ := 64576354) (m₂ := 64576355) (by norm_num)
      (by omega) (by omega) (by omega)
      (by norm_num [dhlFiveCubeUpper]) (by norm_num [dhlFiveCubeUpper])
      (by norm_num [dhlFiveCubeUpper])
      N hlo (by norm_num [triadRem9, dhlFiveCubeUpper]; exact hhi) h4
  · rw [h5] at hhi; dsimp [dhlExactSixCubeClassTop] at hhi
    exact dhl_leapfrogB_six_cubes h (M := 5) (K := 44473226)
      (me := 66709836) (mo := 66709838) (by norm_num)
      (fun i hi hev => by dsimp [leapB]; omega)
      (fun i hi hodd => by dsimp [leapB]; omega)
      (by norm_num [dhlFiveCubeUpper]) (by norm_num [dhlFiveCubeUpper])
      N hlo (by norm_num [leapB, triadRem9, dhlFiveCubeUpper]; exact hhi) h5
  · rw [h6] at hhi; dsimp [dhlExactSixCubeClassTop] at hhi
    exact dhl_unit_triad_six_cubes h (M := 6) (K := 94341961)
      (m₀ := 94341960) (m₁ := 94341958) (m₂ := 94341959) (by norm_num)
      (by omega) (by omega) (by omega)
      (by norm_num [dhlFiveCubeUpper]) (by norm_num [dhlFiveCubeUpper])
      (by norm_num [dhlFiveCubeUpper])
      N hlo (by norm_num [triadRem9, dhlFiveCubeUpper]; exact hhi) h6
  · rw [h7] at hhi; dsimp [dhlExactSixCubeClassTop] at hhi
    exact dhl_leapfrogA_six_cubes h (M := 7) (K := 44473449)
      (me := 66710172) (mo := 66710170) (by norm_num)
      (fun i hi hev => by dsimp [leapA]; omega)
      (fun i hi hodd => by dsimp [leapA]; omega)
      (by norm_num [dhlFiveCubeUpper]) (by norm_num [dhlFiveCubeUpper])
      N hlo (by norm_num [leapA, triadRem9, dhlFiveCubeUpper]; exact hhi) h7
  · rw [h8] at hhi; dsimp [dhlExactSixCubeClassTop] at hhi
    exact dhl_leapfrogA_six_cubes h (M := 8) (K := 40672090)
      (me := 61008132) (mo := 61008133) (by norm_num)
      (fun i hi hev => by dsimp [leapA]; omega)
      (fun i hi hodd => by dsimp [leapA]; omega)
      (by norm_num [dhlFiveCubeUpper]) (by norm_num [dhlFiveCubeUpper])
      N hlo (by norm_num [leapA, triadRem9, dhlFiveCubeUpper]; exact hhi) h8

private lemma dhlFiveCubeUpper_le_max (r : ℕ) :
    dhlFiveCubeUpper r ≤ 26701751514563071 := by
  match r with
  | 0 => norm_num [dhlFiveCubeUpper]
  | 1 => norm_num [dhlFiveCubeUpper]
  | 2 => norm_num [dhlFiveCubeUpper]
  | 3 => norm_num [dhlFiveCubeUpper]
  | 4 => norm_num [dhlFiveCubeUpper]
  | 5 => norm_num [dhlFiveCubeUpper]
  | 6 => norm_num [dhlFiveCubeUpper]
  | 7 => norm_num [dhlFiveCubeUpper]
  | _ + 8 => norm_num [dhlFiveCubeUpper]

private lemma first_miss_obstruction_of_bounds {N_miss k_lo : ℕ}
    (h_top : N_miss < (k_lo + 3) ^ 3)
    (h_m2 : dhlFiveCubeUpper ((N_miss - (k_lo + 2) ^ 3) % 9) < N_miss - (k_lo + 2) ^ 3)
    (h_m1 : dhlFiveCubeUpper ((N_miss - (k_lo + 1) ^ 3) % 9) < N_miss - (k_lo + 1) ^ 3)
    (h_lo : 26701751514563071 < N_miss - k_lo ^ 3)
    (k : ℕ) :
    ¬ (k ^ 3 ≤ N_miss ∧
        1290741 ≤ N_miss - k ^ 3 ∧
        N_miss - k ^ 3 ≤ dhlFiveCubeUpper ((N_miss - k ^ 3) % 9)) := by
  rintro ⟨hk_cube, _hlo, hhi⟩
  rcases le_or_gt (k_lo + 3) k with hge3 | hlt3
  · have hpow : (k_lo + 3) ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hge3 3
    omega
  · rcases eq_or_lt_of_le (show k ≤ k_lo + 2 by omega) with rfl | hlt2
    · omega
    · rcases eq_or_lt_of_le (show k ≤ k_lo + 1 by omega) with rfl | hlt1
      · omega
      · have hkle : k ≤ k_lo := by omega
        have hpow : k ^ 3 ≤ k_lo ^ 3 := Nat.pow_le_pow_left hkle 3
        have hmax := dhlFiveCubeUpper_le_max ((N_miss - k ^ 3) % 9)
        omega

/-- **Matching 9-Class Universal Sharpness / First-Miss Obstruction**:
For every residue class `M ∈ {0, …, 8}` modulo `9`, the very next integer in that residue class
above `dhlExactSixCubeClassTop M`—namely `N_miss = dhlExactSixCubeClassTop M + 9` (`N_miss % 9 = M`)—
fails for **every** `k : ℕ` to have `N_miss - k^3` land inside `[1290741, dhlFiveCubeUpper ((N_miss - k^3) % 9)]`. -/
theorem deshouillers_exact_nine_class_first_miss_obstruction
    (M : ℕ) (hM : M < 9) (k : ℕ) :
    let N_miss := dhlExactSixCubeClassTop M + 9
    ¬ (k ^ 3 ≤ N_miss ∧
        1290741 ≤ N_miss - k ^ 3 ∧
        N_miss - k ^ 3 ≤ dhlFiveCubeUpper ((N_miss - k ^ 3) % 9)) := by
  have hm :
      M = 0 ∨ M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨ M = 7 ∨ M = 8 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first_miss_obstruction_of_bounds (k_lo := 61007314)
      (by norm_num [dhlExactSixCubeClassTop])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop]) k
  · exact first_miss_obstruction_of_bounds (k_lo := 61007312)
      (by norm_num [dhlExactSixCubeClassTop])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop]) k
  · exact first_miss_obstruction_of_bounds (k_lo := 61007723)
      (by norm_num [dhlExactSixCubeClassTop])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop]) k
  · exact first_miss_obstruction_of_bounds (k_lo := 64575938)
      (by norm_num [dhlExactSixCubeClassTop])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop]) k
  · exact first_miss_obstruction_of_bounds (k_lo := 64576355)
      (by norm_num [dhlExactSixCubeClassTop])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop]) k
  · exact first_miss_obstruction_of_bounds (k_lo := 66709838)
      (by norm_num [dhlExactSixCubeClassTop])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop]) k
  · exact first_miss_obstruction_of_bounds (k_lo := 94341959)
      (by norm_num [dhlExactSixCubeClassTop])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop]) k
  · exact first_miss_obstruction_of_bounds (k_lo := 66710172)
      (by norm_num [dhlExactSixCubeClassTop])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop]) k
  · exact first_miss_obstruction_of_bounds (k_lo := 61008133)
      (by norm_num [dhlExactSixCubeClassTop])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop, dhlFiveCubeUpper])
      (by norm_num [dhlExactSixCubeClassTop]) k

/-! ## 4. DHL Table 1 (`396953532`) Two-Shift Bridge and Contiguous Six-Cube Extensions

While `deshouillers_exact_nine_class_first_miss_obstruction` is sharp for the `4 × 10^8`-rounded
five-cube windows `dhlFiveCubeUpper`, Table 1 of Deshouillers, Hennecart, and Landreau
(*Math. Comp.* 69 (2000), p. 423) reports `396953532` as the actual last `0 (mod 9)` four-cube
exception through `4.5 × 10^11` (so every multiple of `9` in `[396953541, 450000000000]` is a sum of
four cubes). Incorporating this sharper published input:

1. Subtracting `61007314^3 + 223509^3` maps `[227062667137579367113369, 227062667138028967536373]`
   (`N ≡ 1 (mod 9)`) onto multiples of `9` in `[399576996, 450000000000] ⊆ [396953541, 450000000000]`,
   bridging the class-`1` gap and yielding contiguous six-cube coverage across
   **`[1290741, 227062667138028967536381]`** when combined with the other eight classes.
2. Furthermore, using `A₀ = 396953541` advances the `0 (mod 9)` five-cube ascent by an extra step
   (`K = 74503`, `c_max = 223509`, `U₀' = 11166126640061229 > U₈ > U₁`), lifting contiguous
   five-cube coverage to `11165826905104851` and contiguous six-cube coverage all the way to
   **`[1290741, 227067233930272948346918]`** (`4.5668 × 10^15` integers further).
-/

/-- Explicit Table 1 `0 (mod 9)` four-cube hypothesis of Deshouillers, Hennecart, and Landreau
(*Math. Comp.* 69 (2000), Table 1, p. 423: `396953532` is the last `0 (mod 9)` four-cube exception
up to `450000000000`, so every multiple of `9` in `[396953541, 450000000000]` is a sum of four cubes). -/
def DeshouillersTable1ZeroMod9 : Prop :=
  ∀ n : ℕ, 396953541 ≤ n → n ≤ 450000000000 → n % 9 = 0 → IsSumOfCubes 4 n

/-- **DHL Table 1 Two-Shift Class-1 Bridge (`61007314^3 + 223509^3`)**:
Under `DeshouillersTable1ZeroMod9`, every `N ≡ 1 (mod 9)` in
`[227062667137579367113369, 227062667138028967536373]` satisfies
`N - 61007314^3 - 223509^3 ∈ [399576996, 450000000000]` (`≡ 0 (mod 9)`), and is therefore a sum of
six nonnegative cubes. -/
theorem deshouillers_table1_two_shift_class_one_bridge
    (hT1 : DeshouillersTable1ZeroMod9) :
    ∀ N : ℕ, 227062667137579367113369 ≤ N → N ≤ 227062667138028967536373 →
      N % 9 = 1 → IsSumOfCubes 6 N := by
  intro N hlo hhi hmod
  have hS : 223509 ^ 3 + 61007314 ^ 3 = 227062667137578967536373 := by norm_num
  let n : ℕ := N - 227062667137578967536373
  have hn_lo : 396953541 ≤ n := by dsimp [n]; omega
  have hn_hi : n ≤ 450000000000 := by dsimp [n]; omega
  have hn_mod : n % 9 = 0 := by dsimp [n]; omega
  have hn_add : n + 223509 ^ 3 + 61007314 ^ 3 = N := by
    rw [Nat.add_assoc, hS]; dsimp [n]; omega
  rw [← hn_add]
  exact isSumOfCubes_add_two (hT1 n hn_lo hn_hi hn_mod) 223509 61007314

/-- **Contiguous Six-Cube Coverage through `227062667138028967536381` via DHL Table 1 Bridge**:
Combining `deshouillers_table1_two_shift_class_one_bridge` on `N ≡ 1 (mod 9)` with
`deshouillers_exact_nine_class_six_cubes` across all nine residue classes proves contiguous
six-cube representability on `[1290741, 227062667138028967536381]`. -/
theorem deshouillers_table1_contiguous_six_cubes_to_227062667138028967536381
    (h : DeshouillersPublishedTables) (hT1 : DeshouillersTable1ZeroMod9) :
    ∀ N : ℕ, 1290741 ≤ N → N ≤ 227062667138028967536381 → IsSumOfCubes 6 N := by
  intro N hlo hhi
  have hmod :
      N % 9 = 0 ∨ N % 9 = 1 ∨ N % 9 = 2 ∨ N % 9 = 3 ∨ N % 9 = 4 ∨
      N % 9 = 5 ∨ N % 9 = 6 ∨ N % 9 = 7 ∨ N % 9 = 8 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact deshouillers_exact_nine_class_six_cubes h N hlo
      (by rw [h0]; norm_num [dhlExactSixCubeClassTop]; omega)
  · rcases le_or_gt N 227062667137579367113360 with hle | hgt
    · exact deshouillers_exact_nine_class_six_cubes h N hlo
        (by rw [h1]; norm_num [dhlExactSixCubeClassTop]; omega)
    · exact deshouillers_table1_two_shift_class_one_bridge hT1 N (by omega) (by omega) h1
  · exact deshouillers_exact_nine_class_six_cubes h N hlo
      (by rw [h2]; norm_num [dhlExactSixCubeClassTop]; omega)
  · exact deshouillers_exact_nine_class_six_cubes h N hlo
      (by rw [h3]; norm_num [dhlExactSixCubeClassTop]; omega)
  · exact deshouillers_exact_nine_class_six_cubes h N hlo
      (by rw [h4]; norm_num [dhlExactSixCubeClassTop]; omega)
  · exact deshouillers_exact_nine_class_six_cubes h N hlo
      (by rw [h5]; norm_num [dhlExactSixCubeClassTop]; omega)
  · exact deshouillers_exact_nine_class_six_cubes h N hlo
      (by rw [h6]; norm_num [dhlExactSixCubeClassTop]; omega)
  · exact deshouillers_exact_nine_class_six_cubes h N hlo
      (by rw [h7]; norm_num [dhlExactSixCubeClassTop]; omega)
  · exact deshouillers_exact_nine_class_six_cubes h N hlo
      (by rw [h8]; norm_num [dhlExactSixCubeClassTop]; omega)

/-- Full Table-1 upgraded contiguous five-cube interval `[1290741, 11165826905104851]`
(`0 (mod 9)` lifted to `450000000000 + 223509^3 = 11166126640061229 > U₁`). -/
theorem deshouillers_table1_five_cubes_to_11165826905104851
    (h : DeshouillersPublishedTables) (hT1 : DeshouillersTable1ZeroMod9) :
    ∀ n : ℕ, 1290741 ≤ n → n ≤ 11165826905104851 → IsSumOfCubes 5 n := by
  intro n hlo hhi
  by_cases hn0 : n % 9 = 0
  · exact dhl_four_to_five_class (r₀ := 0) (δ := 0) (R := 0) (A := 396953541)
      (B := 450000000000) (K := 74503) (Or.inl rfl) (Or.inl rfl)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hT1 h.five_base n hlo (by norm_num; omega) hn0
  · refine deshouillers_five_cubes_all_nine_classes h n hlo ?_
    have hmod :
        n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
        n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
    rcases hmod with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · rw [h1]; norm_num [dhlFiveCubeUpper]; omega
    · rw [h2]; norm_num [dhlFiveCubeUpper]; omega
    · rw [h3]; norm_num [dhlFiveCubeUpper]; omega
    · rw [h4]; norm_num [dhlFiveCubeUpper]; omega
    · rw [h5]; norm_num [dhlFiveCubeUpper]; omega
    · rw [h6]; norm_num [dhlFiveCubeUpper]; omega
    · rw [h7]; norm_num [dhlFiveCubeUpper]; omega
    · rw [h8]; norm_num [dhlFiveCubeUpper]; omega

/-- **Full Table-1 Upgraded Contiguous Six-Cube Ascent to `227067233930272948346918`**:
Lifting `U₀` via `DeshouillersTable1ZeroMod9` shifts the global five-cube bottleneck to
`U₁ = 11165826905104843` and extends contiguous six-cube coverage by a further `4.5668 × 10^15`
integers to `[1290741, 227067233930272948346918]`. -/
theorem deshouillers_table1_upgraded_contiguous_to_227067233930272948346918
    (h : DeshouillersPublishedTables) (hT1 : DeshouillersTable1ZeroMod9) :
    ∀ N : ℕ, 1290741 ≤ N → N ≤ 227067233930272948346918 → IsSumOfCubes 6 N := by
  have hasc := dickson_variable_modular_cube_ascent (s := 5) (M := 1) (R := 0) (A := 1290741)
    le_rfl (fun i => i) (fun _ => 11165826905104851)
    (fun _ n hA hB _ => deshouillers_table1_five_cubes_to_11165826905104851 h hT1 n hA hB)
    (fun _ => Nat.mod_one _)
    61007723
    (fun i hi => by
      have hi_le : i ≤ 61007722 := by omega
      have hsq : i * i ≤ 61007722 * 61007722 := Nat.mul_le_mul hi_le hi_le
      have hid : (i + 1) ^ 3 = i ^ 3 + (3 * (i * i) + 3 * i + 1) := by ring
      rw [hid]; omega)
  intro N hlo hhi
  exact hasc N (by simpa using hlo) (by norm_num; exact hhi) (Nat.mod_one N)

end TruthMines.WaringCubesQuadraticAscent
