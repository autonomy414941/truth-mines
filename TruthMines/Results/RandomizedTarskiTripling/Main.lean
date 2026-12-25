module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import TruthMines.Results.RandomizedTarskiTripling.Tripling

/-!
# Randomized Dimension-Tripling Query Lower Bounds for Tarski Fixed Points

This module proves (via the decoupled `(w, L)` random-jump sublabel hierarchy in `Tripling.lean`)
the main randomized query-complexity lower bounds for finding Tarski fixed points on finite
`d`-dimensional grids `Grid n d` under the unique-fixed-point promise `IsUniqueTarski`:

1. `exists_unique_tarski_hard_instance` and `randomized_tarski_parametric_lower_bound`:
   all-`(k, b, δ)` master randomized query lower bound across recursion depth `k` (dimension
   `d ≥ 2 * 3 ^ k`) and dyadic stripe-width parameter `b ≥ 1` (`w = 4 ^ b`), valid for any
   finite-distribution randomized adaptive query algorithm (see `LasVegas.lean` for the
   measure-theoretic unbounded random-tape extension).
2. `six_dim_randomized_tarski_cubic_lower_bound`: proves an explicit `(log₂ n)^3 / 3145728`
   expected-query lower bound for every `d ≥ 6` and `n ≥ 2 ^ 23` against randomized algorithms
   succeeding with probability at least `1 / 2` on unique-fixed-point monotone maps. Combined with
   the `O((log n)^3)` deterministic upper bound of Chen, Gao, Li, Rubinstein, and Yannakakis
   (`arXiv:2610.07055v1`) for `5 ≤ d ≤ 10`, this newly settles randomized query complexity at
   `Θ((log n)^3)` in dimensions `d ∈ {6, 7}` (and recovers `Θ((log n)^3)` for `8 ≤ d ≤ 10`, already
   known via Li, Ma, Yang, and Zhao, `arXiv:2610.16209v1`).
3. `randomized_tarski_tripling_lower_bound`: explicit closed-form dimension-tripling randomized
   query lower bound of exponent `2 + ⌊log₃(d / 2)⌋` across all dimensions `d ≥ 2` and
   quasipolynomial grid widths `n ≥ 2 ^ (6 * (⌊log₃(d / 2)⌋ + 2) ^ 2)`, resolving the open
   randomized extension posed by Zólomy (`arXiv:2610.21785v1`, Section 1). Compared to the
   extrapolated `2 + ⌊log₄(d / 2)⌋` exponent of dimension-quadrupling constructions (`Li et al.`,
   `arXiv:2610.16209v1`, Section 5), this upgrades the asymptotic randomized exponent base from
   `log₄ d` to `log₃ d`, strictly increasing the integer exponent whenever
   `⌊log₃(d / 2)⌋ > ⌊log₄(d / 2)⌋` (namely `d ∈ {6, 7}`, `18 ≤ d ≤ 31`, `54 ≤ d ≤ 127`, and every
   `d ≥ 162`).
-/

@[expose] public section

namespace TruthMines.Results.RandomizedTarskiTripling

/-- Master hard-instance existence theorem: for every recursion depth `k ≥ 0`, scale `b ≥ 1`,
dimension `d ≥ 2 * 3 ^ k`, grid width `n ≥ gridSize (4 ^ b) k`, and randomized adaptive query
algorithm `A` making at most `Q` expected queries on every unique-fixed-point monotone map, there
exists a monotone map `f : Grid n d → Grid n d` with a unique fixed point on which `A` succeeds
with probability at most `(1 / 2) ^ b + (8 * 24 ^ k) * Q / b ^ (k + 2)`. -/
theorem exists_unique_tarski_hard_instance_aux
    (k b n d : ℕ) (hb : 1 ≤ b) (hd : 2 * 3 ^ k ≤ d) (hn : gridSize (4 ^ b) k ≤ n)
    (A : RandomizedQueryAlg n d) (Q : ℝ)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) :
    ∃ f : Grid n d → Grid n d,
      IsUniqueTarski f ∧
        A.successProb f ≤
          (1 / 2 : ℝ) ^ b + ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2)) := by
  have hw : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by decide)
  have hw2 : 2 ≤ 4 ^ b :=
    le_trans (by decide : 2 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  have hn₀ : 1 ≤ gridSize (4 ^ b) k := gridWidth_pos hw k (4 ^ b)
  have : Nonempty (LevelSeed (4 ^ b) k (4 ^ b)) := nonempty_levelSeed hw k (4 ^ b)
  have : Nonempty (Fin (4 ^ b)) := ⟨⟨0, hw⟩⟩
  let fam : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b) → Grid n d → Grid n d :=
    fun p => embedGridMap hn₀ hn hd (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2)
  have hfam : ∀ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b), IsUniqueTarski (fam p) :=
    fun p => embedGridMap_isUniqueTarski hn₀ hn hd
      (levelMap_isUniqueTarski (4 ^ b) k (4 ^ b) hw2 hw p.1 p.2)
  obtain ⟨p, hp⟩ := yao_exists_hard_instance fam hfam
    ((1 / 2 : ℝ) ^ b)
    ((8 * 24 ^ k : ℝ) / ((b : ℝ) ^ (k + 2)))
    (by positivity)
    (fun T => embedded_levelMap_tree_succeeds_sum_le_real k b n d hb hd hn T)
    A Q hQ
  exact ⟨fam p, hfam p, by simpa only [div_mul_eq_mul_div] using hp⟩

/-- Parametric all-`(k, b, δ)` randomized query-complexity lower bound for unique-fixed-point
Tarski instances in dimension `d ≥ 2 * 3 ^ k`. -/
theorem randomized_tarski_parametric_lower_bound_aux
    (k b n d : ℕ) (hb : 1 ≤ b) (hd : 2 * 3 ^ k ≤ d) (hn : gridSize (4 ^ b) k ≤ n)
    (A : RandomizedQueryAlg n d) (δ Q : ℝ)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → δ ≤ A.successProb f)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) :
    (δ - (1 / 2 : ℝ) ^ b) * (((b : ℝ) ^ (k + 2)) / (8 * 24 ^ k : ℝ)) ≤ Q := by
  obtain ⟨f, hf, hprob⟩ := exists_unique_tarski_hard_instance_aux k b n d hb hd hn A Q hQ
  have hδ : δ ≤ (1 / 2 : ℝ) ^ b + ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2)) :=
    le_trans (hsucc f hf) hprob
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ (k + 2) := by positivity
  have hden_pos : (0 : ℝ) < (8 * 24 ^ k : ℝ) := by positivity
  have hsub : δ - (1 / 2 : ℝ) ^ b ≤ ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2)) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hsub (div_nonneg hb_pos.le hden_pos.le)
  have hrhs :
      (((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2))) *
          (((b : ℝ) ^ (k + 2)) / (8 * 24 ^ k : ℝ)) = Q := by
    field_simp [hb_pos.ne', hden_pos.ne']
  linarith

/-- Cubic `Ω((log n)^3)` randomized query-complexity lower bound for Tarski fixed points in
dimension `d ≥ 6` (`n ≥ 2 ^ 23`). Combined with the `O((log n)^3)` deterministic upper bound of
Chen, Gao, Li, Rubinstein, and Yannakakis (`arXiv:2610.07055v1`) for `5 ≤ d ≤ 10`, this newly
settles randomized query complexity at `Θ((log n)^3)` in dimensions `d ∈ {6, 7}`. -/
theorem six_dim_randomized_tarski_cubic_lower_bound_aux
    (n d : ℕ) (hd : 6 ≤ d) (hn : 2 ^ 23 ≤ n)
    (A : RandomizedQueryAlg n d) (Q : ℝ)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → (1 / 2 : ℝ) ≤ A.successProb f)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) :
    ((Nat.log 2 n : ℝ) ^ 3) / 3145728 ≤ Q := by
  set L := Nat.log 2 n
  have hL23 : 23 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  set b := (L - 3) / 10
  have hb2 : 2 ≤ b := by omega
  have hn_ne : n ≠ 0 := by
    have : 1 ≤ 2 ^ 23 := Nat.one_le_two_pow
    omega
  have hgs : gridSize (4 ^ b) 1 ≤ n := by
    calc
      gridSize (4 ^ b) 1
          ≤ 2 ^ (10 * b + 3) := gridSize_one_le b hb2
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := Nat.pow_log_le_self 2 hn_ne
  have hparam := randomized_tarski_parametric_lower_bound_aux 1 b n d
    (by omega) (by omega) hgs A (1 / 2) Q hsucc hQ
  have hpow_half : (1 / 2 : ℝ) ^ b ≤ (1 / 4 : ℝ) := by
    calc
      (1 / 2 : ℝ) ^ b
          ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb2
      _ = 1 / 4 := by norm_num
  have hLb_nat : L ≤ 16 * b := by omega
  have hLb_real : (L : ℝ) / 16 ≤ (b : ℝ) := by
    have : (L : ℝ) ≤ 16 * (b : ℝ) := by exact_mod_cast hLb_nat
    linarith
  have hcube : ((L : ℝ) / 16) ^ 3 ≤ (b : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hLb_real 3
  calc
    (L : ℝ) ^ 3 / 3145728
        = (1 / 4 : ℝ) * ((((L : ℝ) / 16) ^ 3) / (8 * 24 ^ 1 : ℝ)) := by ring
    _ ≤ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ b) * (((b : ℝ) ^ (1 + 2)) / (8 * 24 ^ 1 : ℝ)) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
          exact div_le_div_of_nonneg_right hcube (by positivity)
    _ ≤ Q := hparam

/-- General dimension-tripling randomized query-complexity lower bound of exponent
`2 + ⌊log₃(d / 2)⌋` across all dimensions `d ≥ 2` and quasipolynomial grid widths
`n ≥ 2 ^ (6 * (⌊log₃(d / 2)⌋ + 2) ^ 2)`. -/
theorem randomized_tarski_tripling_lower_bound_aux
    (n d : ℕ) (hd : 2 ≤ d) (hn : 2 ^ (6 * (Nat.log 3 (d / 2) + 2) ^ 2) ≤ n)
    (A : RandomizedQueryAlg n d) (Q : ℝ)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → (1 / 2 : ℝ) ≤ A.successProb f)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) :
    (((Nat.log 2 n : ℝ) / (6 * ((Nat.log 3 (d / 2) + 2 : ℕ) : ℝ) ^ 2)) ^
        (Nat.log 3 (d / 2) + 2)) /
      (32 * (24 : ℝ) ^ (Nat.log 3 (d / 2))) ≤ Q := by
  set k := Nat.log 3 (d / 2)
  have hd_div : d / 2 ≠ 0 := by omega
  have h3k : 3 ^ k ≤ d / 2 := Nat.pow_log_le_self 3 hd_div
  have h23k : 2 * 3 ^ k ≤ d := by omega
  set L := Nat.log 2 n
  have hL_ge : 6 * (k + 2) ^ 2 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  set M := 3 * (k + 2) ^ 2
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have h2M_le : 2 * M ≤ L := by dsimp only [M]; linarith
  set b := L / M
  have hb2 : 2 ≤ b := (Nat.le_div_iff_mul_le hM_pos).mpr (by linarith)
  have hn_ne : n ≠ 0 := by
    have : 1 ≤ 2 ^ (6 * (k + 2) ^ 2) := Nat.one_le_two_pow
    omega
  have h3bk : 3 * b * (k + 2) ^ 2 ≤ L := by
    calc
      3 * b * (k + 2) ^ 2
          = b * M := by dsimp only [M]; ring
      _ ≤ L := Nat.div_mul_le_self L M
  have hgs : gridSize (4 ^ b) k ≤ n := by
    calc
      gridSize (4 ^ b) k
          ≤ 2 ^ (3 * b * (k + 2) ^ 2) := gridSize_le_two_pow b k hb2
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) h3bk
      _ ≤ n := Nat.pow_log_le_self 2 hn_ne
  have hparam := randomized_tarski_parametric_lower_bound_aux k b n d
    (by omega) h23k hgs A (1 / 2) Q hsucc hQ
  have hpow_half : (1 / 2 : ℝ) ^ b ≤ (1 / 4 : ℝ) := by
    calc
      (1 / 2 : ℝ) ^ b
          ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb2
      _ = 1 / 4 := by norm_num
  have hLb_nat : L ≤ (6 * (k + 2) ^ 2) * b := by
    have hdm : M * b + L % M = L := Nat.div_add_mod L M
    have hmod : L % M < M := Nat.mod_lt L hM_pos
    have hMb : M * 2 ≤ M * b := Nat.mul_le_mul_left M hb2
    have h2Mb : (2 * M) * b = M * b + M * b := by ring
    have h6M : 6 * (k + 2) ^ 2 = 2 * M := by dsimp only [M]; ring
    rw [h6M]
    linarith
  have hden_pos : (0 : ℝ) < 6 * ((k + 2 : ℕ) : ℝ) ^ 2 := by positivity
  have hLb_real : (L : ℝ) / (6 * ((k + 2 : ℕ) : ℝ) ^ 2) ≤ (b : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    have hcast : (L : ℝ) ≤ ((6 * (k + 2) ^ 2 : ℕ) : ℝ) * (b : ℝ) := by
      exact_mod_cast hLb_nat
    have h6_eq : ((6 * (k + 2) ^ 2 : ℕ) : ℝ) = 6 * ((k + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; ring
    rw [h6_eq] at hcast
    linarith
  have hpow_b :
      ((L : ℝ) / (6 * ((k + 2 : ℕ) : ℝ) ^ 2)) ^ (k + 2) ≤ (b : ℝ) ^ (k + 2) :=
    pow_le_pow_left₀ (by positivity) hLb_real (k + 2)
  have h24_eq : (8 * 24 ^ k : ℝ) = 8 * (24 : ℝ) ^ k := by norm_num
  calc
    (((L : ℝ) / (6 * ((k + 2 : ℕ) : ℝ) ^ 2)) ^ (k + 2)) / (32 * (24 : ℝ) ^ k)
        = (1 / 4 : ℝ) *
            ((((L : ℝ) / (6 * ((k + 2 : ℕ) : ℝ) ^ 2)) ^ (k + 2)) / (8 * (24 : ℝ) ^ k)) := by
          ring
    _ ≤ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ b) * (((b : ℝ) ^ (k + 2)) / (8 * 24 ^ k : ℝ)) := by
          rw [h24_eq]
          refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
          exact div_le_div_of_nonneg_right hpow_b (by positivity)
    _ ≤ Q := hparam

end TruthMines.Results.RandomizedTarskiTripling
