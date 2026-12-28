/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.Basic

/-!
# Exact Half-Horizon Bilinear Duality and Backward Dynamic Programming

In any `FeasibleProfile q n` (`n ≥ 4`), let `h = ⌊n / 2⌋`. Because every convolution sum
`∑_{i = 1}^{m - 1} l_i r_{m - i}` at levels `m ≤ n` satisfies `m ≤ 2h + 1`, no product `l_i * r_j`
with `i + j ≤ n` can ever have both `i > h` and `j > h`. Consequently, once the half-horizon prefix
`(l_1, …, l_h, r_1, …, r_h)` is fixed, all post-horizon decisions `(l_{h+1}, …, l_{n-1})` enter the
code size `F.size` purely linearly and decouple backwards from level `n - 1` down to level `h + 1`.

This module proves:

1. **Exact Half-Horizon Upper Bound (`profile_size_le_halfHorizonDP`)**:
   every `F : FeasibleProfile q n` (`n ≥ 4`) satisfies
   `F.size ≤ halfHorizonDP n F.l F.r`.
2. **Exact Integer Concave-Quadratic Maximizer (`evalQuadInt`, `maxQuadRange`, `le_maxQuadRange`)**:
   shared concave-quadratic upper-bound helper used by the pure-`ℕ` adaptive bisection
   verifiers in `Length9Classifications.lean` and `Length10Classifications.lean`.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-! ### 1. Half-Horizon Backward Dynamic Programming Table and Duality Identity -/

/-- Primitive-recursive table computing backward dynamic programming weights `W(0), …, W(s)`. -/
def halfHorizonTable (l r : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 1
  | s + 1 =>
      let prev := halfHorizonTable l r s
      let cl := ∑ d ∈ Finset.Icc 1 (s + 1), prev (s + 1 - d) * r d
      let cr := ∑ d ∈ Finset.Icc 1 (s + 1), prev (s + 1 - d) * l d
      fun u => if u = s + 1 then max cl cr else prev u

/-- Backward sensitivity weight `W(u)` at distance `u = n - m` from the top level `n`. -/
def halfHorizonWeight (l r : ℕ → ℕ) (u : ℕ) : ℕ :=
  halfHorizonTable l r u u

private lemma halfHorizonTable_eq_of_le (l r : ℕ → ℕ) :
    ∀ {s u : ℕ}, u ≤ s → halfHorizonTable l r s u = halfHorizonWeight l r u
  | 0, u, hu => by
      have hu0 : u = 0 := by omega
      subst hu0; rfl
  | s + 1, u, hu => by
      by_cases heq : u = s + 1
      · subst heq; rfl
      · have hle : u ≤ s := by omega
        dsimp [halfHorizonTable]
        simp only [heq, ↓reduceIte]
        exact halfHorizonTable_eq_of_le l r hle

@[simp]
lemma halfHorizonWeight_zero (l r : ℕ → ℕ) : halfHorizonWeight l r 0 = 1 := rfl

/-- Left branch weight `C_L(u) = ∑_{d = 1}^u W(u - d) r_d` for `u ≥ 1`. -/
def halfHorizonBranchL (l r : ℕ → ℕ) (u : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 u, halfHorizonWeight l r (u - d) * r d

/-- Right branch weight `C_R(u) = ∑_{d = 1}^u W(u - d) l_d` for `u ≥ 1`. -/
def halfHorizonBranchR (l r : ℕ → ℕ) (u : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 u, halfHorizonWeight l r (u - d) * l d

lemma halfHorizonWeight_succ (l r : ℕ → ℕ) (s : ℕ) :
    halfHorizonWeight l r (s + 1) =
      max (halfHorizonBranchL l r (s + 1)) (halfHorizonBranchR l r (s + 1)) := by
  unfold halfHorizonWeight halfHorizonTable halfHorizonBranchL halfHorizonBranchR
  dsimp only
  simp only [↓reduceIte]
  congr 1
  · apply Finset.sum_congr rfl
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    rw [halfHorizonTable_eq_of_le l r (by omega)]
  · apply Finset.sum_congr rfl
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    rw [halfHorizonTable_eq_of_le l r (by omega)]

/-- Base convolution input at level `m > ⌊n / 2⌋` coming purely from pairs `(i, m - i)` with
both `i ≤ ⌊n / 2⌋` and `m - i ≤ ⌊n / 2⌋`. -/
def halfHorizonBase (n : ℕ) (l r : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc (m - n / 2) (min (n / 2) (m - 1)), l i * r (m - i)

/-- Exact Half-Horizon Backward Dynamic Programming functional `halfHorizonDP n l r`, depending
only on the half-horizon prefix `(l_1, …, l_{⌊n/2⌋}, r_1, …, r_{⌊n/2⌋})`. -/
def halfHorizonDP (n : ℕ) (l r : ℕ → ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc (n / 2 + 1) n, halfHorizonWeight l r (n - m) * halfHorizonBase n l r m

private lemma conv_split_halfHorizon {n m : ℕ} (hn : 4 ≤ n)
    (hm_lo : n / 2 + 1 ≤ m) (hm_hi : m ≤ n) (l r : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 (m - 1), l i * r (m - i) =
      halfHorizonBase n l r m +
      (∑ j ∈ Finset.Icc (n / 2 + 1) (m - 1), l j * r (m - j)) +
      (∑ j ∈ Finset.Icc (n / 2 + 1) (m - 1), l (m - j) * r j) := by
  set h : ℕ := n / 2
  let S1 : Finset ℕ := Finset.Icc 1 (m - (h + 1))
  let S2 : Finset ℕ := Finset.Icc (m - h) (min h (m - 1))
  let S3 : Finset ℕ := Finset.Icc (h + 1) (m - 1)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases Finset.mem_Icc.mp hi1 with ⟨_, h1⟩
    rcases Finset.mem_Icc.mp hi2 with ⟨h2, _⟩
    omega
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro i hi12 hi3
    rcases Finset.mem_Icc.mp hi3 with ⟨h3, _⟩
    rcases Finset.mem_union.mp hi12 with hi1 | hi2
    · rcases Finset.mem_Icc.mp hi1 with ⟨_, h1⟩; dsimp [h] at *; omega
    · rcases Finset.mem_Icc.mp hi2 with ⟨_, h2⟩; omega
  have hunion : (S1 ∪ S2) ∪ S3 = Finset.Icc 1 (m - 1) := by
    ext i
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_Icc]
    dsimp [h] at *
    omega
  rw [← hunion, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hS1_eq : ∑ i ∈ S1, l i * r (m - i) =
      ∑ j ∈ S3, l (m - j) * r j := by
    refine Finset.sum_bij (fun i _ => m - i) ?_ ?_ ?_ ?_
    · intro i hi; rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i1 hi1 i2 hi2 heq
      rcases Finset.mem_Icc.mp hi1 with ⟨_, h1⟩
      rcases Finset.mem_Icc.mp hi2 with ⟨_, h2⟩
      omega
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rcases Finset.mem_Icc.mp hi with ⟨_, h1⟩
      rw [show m - (m - i) = i by omega]
  rw [hS1_eq]
  unfold halfHorizonBase
  dsimp [S2, S3, h]
  ring

/-- **Exact Half-Horizon Bilinear Duality Identity**:
for every `F : FeasibleProfile q n` (`n ≥ 4`), `halfHorizonDP n F.l F.r` equals `F.size` plus the
sum of post-horizon complementary-slackness deficits at levels `⌊n/2⌋ + 1 ≤ j ≤ n - 1`. -/
theorem halfHorizon_duality_identity {q n : ℕ} (hn : 4 ≤ n) (F : FeasibleProfile q n) :
    F.size +
      ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 1),
        ((halfHorizonWeight F.l F.r (n - j) - halfHorizonBranchL F.l F.r (n - j)) * F.l j +
         (halfHorizonWeight F.l F.r (n - j) - halfHorizonBranchR F.l F.r (n - j)) * F.r j) =
    halfHorizonDP n F.l F.r := by
  set h : ℕ := n / 2
  set W : ℕ → ℕ := halfHorizonWeight F.l F.r
  -- Evaluate `∑_{m = h+1}^n W(n - m) * conv_m` in two ways:
  let conv (m : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 (m - 1), F.l i * F.r (m - i)
  have hLHS : ∑ m ∈ Finset.Icc (h + 1) n, W (n - m) * conv m =
      F.size + ∑ j ∈ Finset.Icc (h + 1) (n - 1), W (n - j) * (F.l j + F.r j) := by
    have hsplit : Finset.Icc (h + 1) n = insert n (Finset.Icc (h + 1) (n - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; dsimp [h]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    have htop : W (n - n) * conv n = F.size := by
      rw [Nat.sub_self]
      change halfHorizonWeight F.l F.r 0 * F.size = F.size
      rw [halfHorizonWeight_zero, Nat.one_mul]
    rw [htop]; congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
    dsimp [conv]
    rw [← F.level_step j (by dsimp [h] at hj_lo; omega) hj_hi]
  have hRHS : ∑ m ∈ Finset.Icc (h + 1) n, W (n - m) * conv m =
      halfHorizonDP n F.l F.r +
      ∑ j ∈ Finset.Icc (h + 1) (n - 1),
        (halfHorizonBranchL F.l F.r (n - j) * F.l j +
         halfHorizonBranchR F.l F.r (n - j) * F.r j) := by
    have hpt : ∑ m ∈ Finset.Icc (h + 1) n, W (n - m) * conv m =
        (∑ m ∈ Finset.Icc (h + 1) n, W (n - m) * halfHorizonBase n F.l F.r m) +
        (∑ m ∈ Finset.Icc (h + 1) n,
          ∑ j ∈ Finset.Icc (h + 1) (m - 1),
            W (n - m) * (F.l j * F.r (m - j) + F.l (m - j) * F.r j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm_lo, hm_hi⟩
      dsimp [conv]
      rw [conv_split_halfHorizon hn (by dsimp [h] at hm_lo; exact hm_lo) hm_hi F.l F.r]
      rw [Nat.mul_add, Nat.mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc,
        ← Finset.sum_add_distrib]
      apply congrArg (W (n - m) * halfHorizonBase n F.l F.r m + ·)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Nat.mul_add]
    rw [hpt]
    change halfHorizonDP n F.l F.r + _ = _
    congr 1
    -- Swap outer sum `m ∈ [h+1, n]` and inner sum `j ∈ [h+1, m-1]` to `j ∈ [h+1, n-1]`, `m ∈ [j+1, n]`
    let f (m j : ℕ) : ℕ := W (n - m) * (F.l j * F.r (m - j) + F.l (m - j) * F.r j)
    have hswap : ∑ m ∈ Finset.Icc (h + 1) n, ∑ j ∈ Finset.Icc (h + 1) (m - 1), f m j =
        ∑ j ∈ Finset.Icc (h + 1) (n - 1), ∑ m ∈ Finset.Icc (j + 1) n, f m j := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨m, j⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hm, hj⟩
        dsimp only at hm hj
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        have h1 : j ≤ n - 1 := by omega
        have h2 : j + 1 ≤ m := by omega
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_Icc.mpr ⟨hj1, h1⟩, Finset.mem_Icc.mpr ⟨h2, hm2⟩⟩
      · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
        exact ⟨heq.2, heq.1⟩
      · rintro ⟨j, m⟩ hq_p
        rcases Finset.mem_sigma.mp hq_p with ⟨hj, hm⟩
        dsimp only at hj hm
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        have h1 : h + 1 ≤ m := by omega
        have h2 : j ≤ m - 1 := by omega
        refine ⟨⟨m, j⟩, ?_, rfl⟩
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_Icc.mpr ⟨h1, hm2⟩, Finset.mem_Icc.mpr ⟨hj1, h2⟩⟩
      · intro _ _; rfl
    rw [hswap]
    apply Finset.sum_congr rfl
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
    -- Reindex `m ∈ [j+1, n]` via `d = m - j ∈ [1, n - j]`
    have hreidx : ∑ m ∈ Finset.Icc (j + 1) n, f m j =
        ∑ d ∈ Finset.Icc 1 (n - j),
          (W (n - j - d) * F.r d * F.l j + W (n - j - d) * F.l d * F.r j) := by
      refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
      · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro m1 hm1 m2 hm2 heq
        rcases Finset.mem_Icc.mp hm1 with ⟨h1, _⟩
        rcases Finset.mem_Icc.mp hm2 with ⟨h2, _⟩
        omega
      · intro d hd; rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
        exact ⟨j + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        dsimp [f]
        have hsub : n - m = n - j - (m - j) := by omega
        rw [hsub]; ring
    rw [hreidx, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rfl
  -- Combine `hLHS` and `hRHS`:
  have hcomb : F.size + ∑ j ∈ Finset.Icc (h + 1) (n - 1), W (n - j) * (F.l j + F.r j) =
      halfHorizonDP n F.l F.r +
      ∑ j ∈ Finset.Icc (h + 1) (n - 1),
        (halfHorizonBranchL F.l F.r (n - j) * F.l j +
         halfHorizonBranchR F.l F.r (n - j) * F.r j) := hLHS.symm.trans hRHS
  -- Show each `W(n - j) * (l_j + r_j)` splits into `(W - cL)*l_j + (W - cR)*r_j + (cL*l_j + cR*r_j)`:
  have hsplit_def : ∑ j ∈ Finset.Icc (h + 1) (n - 1), W (n - j) * (F.l j + F.r j) =
      (∑ j ∈ Finset.Icc (h + 1) (n - 1),
        ((W (n - j) - halfHorizonBranchL F.l F.r (n - j)) * F.l j +
         (W (n - j) - halfHorizonBranchR F.l F.r (n - j)) * F.r j)) +
      (∑ j ∈ Finset.Icc (h + 1) (n - 1),
        (halfHorizonBranchL F.l F.r (n - j) * F.l j +
         halfHorizonBranchR F.l F.r (n - j) * F.r j)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨_, hj_hi⟩
    obtain ⟨s, hs⟩ : ∃ s, n - j = s + 1 := ⟨n - j - 1, by omega⟩
    have hW_max : W (n - j) =
        max (halfHorizonBranchL F.l F.r (n - j)) (halfHorizonBranchR F.l F.r (n - j)) := by
      dsimp [W]; rw [hs, halfHorizonWeight_succ]
    have hleL : halfHorizonBranchL F.l F.r (n - j) ≤ W (n - j) := by
      rw [hW_max]; exact Nat.le_max_left _ _
    have hleR : halfHorizonBranchR F.l F.r (n - j) ≤ W (n - j) := by
      rw [hW_max]; exact Nat.le_max_right _ _
    calc
      W (n - j) * (F.l j + F.r j)
        = W (n - j) * F.l j + W (n - j) * F.r j := Nat.mul_add _ _ _
      _ = ((W (n - j) - halfHorizonBranchL F.l F.r (n - j)) +
            halfHorizonBranchL F.l F.r (n - j)) * F.l j +
          ((W (n - j) - halfHorizonBranchR F.l F.r (n - j)) +
            halfHorizonBranchR F.l F.r (n - j)) * F.r j := by
            rw [Nat.sub_add_cancel hleL, Nat.sub_add_cancel hleR]
      _ = ((W (n - j) - halfHorizonBranchL F.l F.r (n - j)) * F.l j +
           (W (n - j) - halfHorizonBranchR F.l F.r (n - j)) * F.r j) +
          (halfHorizonBranchL F.l F.r (n - j) * F.l j +
           halfHorizonBranchR F.l F.r (n - j) * F.r j) := by ring
  rw [hsplit_def] at hcomb
  omega

/-- **Exact Half-Horizon Upper Bound**:
every `F : FeasibleProfile q n` (`n ≥ 4`) satisfies `F.size ≤ halfHorizonDP n F.l F.r`. -/
theorem profile_size_le_halfHorizonDP {q n : ℕ} (hn : 4 ≤ n) (F : FeasibleProfile q n) :
    F.size ≤ halfHorizonDP n F.l F.r := by
  have hid := halfHorizon_duality_identity hn F
  omega

/-! ### 2. Exact Integer Concave-Quadratic Maximizer on `[lo, hi]` -/

/-- Integer quadratic evaluation `A_2 x^2 + A_1 x + A_0`. -/
def evalQuadInt (A2 A1 A0 x : ℤ) : ℤ :=
  A2 * x * x + A1 * x + A0

/-- Exact maximum of a strictly concave integer quadratic `A_2 x^2 + A_1 x + A_0` (`A_2 < 0`)
over all integers `x ∈ [lo, hi]` (`lo ≤ hi`). -/
def maxQuadRange (A2 A1 A0 lo hi : ℤ) : ℤ :=
  let K := -A2
  let x0 := A1 / (2 * K)
  let base := max (evalQuadInt A2 A1 A0 lo) (evalQuadInt A2 A1 A0 hi)
  let b1 := if lo ≤ x0 ∧ x0 ≤ hi then max base (evalQuadInt A2 A1 A0 x0) else base
  if lo ≤ x0 + 1 ∧ x0 + 1 ≤ hi then max b1 (evalQuadInt A2 A1 A0 (x0 + 1)) else b1

lemma le_maxQuadRange {A2 A1 A0 lo hi x : ℤ} (hA2 : A2 < 0) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    evalQuadInt A2 A1 A0 x ≤ maxQuadRange A2 A1 A0 lo hi := by
  unfold maxQuadRange
  dsimp only
  set K : ℤ := -A2
  have hK_pos : 0 < K := by dsimp [K]; omega
  have h2K_pos : 0 < 2 * K := by omega
  set x0 : ℤ := A1 / (2 * K)
  have hdiv := Int.mul_ediv_add_emod A1 (2 * K)
  have hmod0 : 0 ≤ A1 % (2 * K) := Int.emod_nonneg A1 (by omega)
  have hmod1 : A1 % (2 * K) < 2 * K := Int.emod_lt_of_pos A1 h2K_pos
  have hx0_lo : 2 * K * x0 ≤ A1 := by dsimp [x0]; linarith
  have hx0_hi : A1 < 2 * K * (x0 + 1) := by dsimp [x0]; linarith
  set base : ℤ := max (evalQuadInt A2 A1 A0 lo) (evalQuadInt A2 A1 A0 hi)
  set b1 : ℤ := if lo ≤ x0 ∧ x0 ≤ hi then max base (evalQuadInt A2 A1 A0 x0) else base
  set b2 : ℤ :=
    if lo ≤ x0 + 1 ∧ x0 + 1 ≤ hi then max b1 (evalQuadInt A2 A1 A0 (x0 + 1)) else b1
  change evalQuadInt A2 A1 A0 x ≤ b2
  have hbase_le_b1 : base ≤ b1 := by
    dsimp [b1]; split_ifs
    · exact le_max_left _ _
    · exact le_refl _
  have hb1_le_b2 : b1 ≤ b2 := by
    dsimp [b2]; split_ifs
    · exact le_max_left _ _
    · exact le_refl _
  have hlo_le : evalQuadInt A2 A1 A0 lo ≤ b2 :=
    (le_max_left _ _).trans (hbase_le_b1.trans hb1_le_b2)
  have hhi_le : evalQuadInt A2 A1 A0 hi ≤ b2 :=
    (le_max_right _ _).trans (hbase_le_b1.trans hb1_le_b2)
  have hA2_eq : A2 = -K := by dsimp [K]; ring
  by_cases hx_le_x0 : x ≤ x0
  · by_cases hhi_le_x0 : hi ≤ x0
    · -- Concave function increasing up to `x0`, so `f(x) ≤ f(hi)`
      refine le_trans ?_ hhi_le
      unfold evalQuadInt; rw [hA2_eq]
      have hid : (-K * hi * hi + A1 * hi + A0) - (-K * x * x + A1 * x + A0) =
          (hi - x) * (A1 - K * (hi + x)) := by ring
      have hfac_nn : 0 ≤ (hi - x) * (A1 - K * (hi + x)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    · -- `lo ≤ x ≤ x0 < hi`, so `lo ≤ x0 ≤ hi`
      have hx0_in : lo ≤ x0 ∧ x0 ≤ hi := ⟨by omega, by omega⟩
      have hx0_le_b1 : evalQuadInt A2 A1 A0 x0 ≤ b1 := by
        dsimp [b1]; simp only [hx0_in]; exact le_max_right _ _
      refine le_trans ?_ (hx0_le_b1.trans hb1_le_b2)
      unfold evalQuadInt; rw [hA2_eq]
      have hid : (-K * x0 * x0 + A1 * x0 + A0) - (-K * x * x + A1 * x + A0) =
          (x0 - x) * (A1 - K * (x0 + x)) := by ring
      have hfac_nn : 0 ≤ (x0 - x) * (A1 - K * (x0 + x)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
  · -- `x ≥ x0 + 1`
    have hx_ge : x0 + 1 ≤ x := by omega
    by_cases hx01_le_lo : x0 + 1 ≤ lo
    · -- Concave function decreasing from `x0 + 1` onward, so `f(x) ≤ f(lo)`
      refine le_trans ?_ hlo_le
      unfold evalQuadInt; rw [hA2_eq]
      have hid : (-K * lo * lo + A1 * lo + A0) - (-K * x * x + A1 * x + A0) =
          (x - lo) * (K * (x + lo) - A1) := by ring
      have hfac_nn : 0 ≤ (x - lo) * (K * (x + lo) - A1) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    · -- `lo > x0 + 1` is false, so `lo ≤ x0` and `x0 + 1 ≤ x ≤ hi`
      have hx01_in : lo ≤ x0 + 1 ∧ x0 + 1 ≤ hi := ⟨by omega, by omega⟩
      have hx01_le_b2 : evalQuadInt A2 A1 A0 (x0 + 1) ≤ b2 := by
        dsimp [b2]; simp only [hx01_in]; exact le_max_right _ _
      refine le_trans ?_ hx01_le_b2
      unfold evalQuadInt; rw [hA2_eq]
      have hid : (-K * (x0 + 1) * (x0 + 1) + A1 * (x0 + 1) + A0) - (-K * x * x + A1 * x + A0) =
          (x - (x0 + 1)) * (K * (x + (x0 + 1)) - A1) := by ring
      have hfac_nn : 0 ≤ (x - (x0 + 1)) * (K * (x + (x0 + 1)) - A1) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith

end TruthMines.NonOverlappingCodes
