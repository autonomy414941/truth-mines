import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import TruthMines.NegativePellStevenhagen.PellNormAndParityCore

/-!
# Rédei Matrices, Four-Rank Obstructions, and Narrow-vs-Wide Class Group Parity

This module formalizes the linear-algebraic core of Rédei–Reichardt theory over `𝔽₂ = ZMod 2`:
- `RedeiMatrix n`: symmetric `n × n` matrices over `ZMod 2` with zero row sums.
- Unconditional all-ones kernel vector, zero trace over `𝔽₂`, and `rank ≤ n - 1` (`n ≥ 1`).
- Exact rank and `4`-rank classification of `2 × 2` and `3 × 3` Rédei matrices (matching the
  `4/8 = 1/2`, `3/8`, `1/8` distribution of `r_4 = 0, 1, 2` for `3`-prime admissible `d`).
- Abstract narrow-vs-wide `2`-group parity theorem: when the narrow-vs-wide kernel class `κ`
  lies in `2 • G` (as forced by local norm solvability at all primes `p ≡ 1 [MOD 4]` and `2`),
  `r_4(G) = 0` unconditionally forces `κ = 0` (solvability of the negative Pell equation).
-/

namespace TruthMines.NegativePellStevenhagen

open Matrix

/-- A Rédei matrix of size `n` over `𝔽₂`: symmetric with every row summing to `0`. -/
structure RedeiMatrix (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (ZMod 2)
  symm : mat.IsSymm
  rowSumZero : ∀ i : Fin n, ∑ j : Fin n, mat i j = 0

/-- The all-ones vector in `(Fin n → ZMod 2)`. -/
def allOnesVec (n : ℕ) : Fin n → ZMod 2 := fun _ => 1

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem RedeiMatrix.mulVec_allOnes {n : ℕ} (R : RedeiMatrix n) :
    R.mat *ᵥ allOnesVec n = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, allOnesVec, R.rowSumZero i]

theorem RedeiMatrix.vecMul_allOnes {n : ℕ} (R : RedeiMatrix n) :
    allOnesVec n ᵥ* R.mat = 0 := by
  ext j
  simp only [Matrix.vecMul, dotProduct, allOnesVec, one_mul, Pi.zero_apply]
  calc
    ∑ i : Fin n, R.mat i j = ∑ i : Fin n, R.mat j i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := congrFun (congrFun R.symm j) i
      simpa [Matrix.transpose_apply] using h
    _ = 0 := R.rowSumZero j

/-- Every Rédei matrix over `𝔽₂` has zero trace. -/
theorem RedeiMatrix.trace_eq_zero {n : ℕ} (R : RedeiMatrix n) :
    R.mat.trace = 0 := by
  have hsum : ∑ i : Fin n, ∑ j : Fin n, R.mat i j = 0 := by
    simp [R.rowSumZero]
  have hprod : ∑ i : Fin n, ∑ j : Fin n, R.mat i j =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), R.mat p.1 p.2 := by
    simpa using (Fintype.sum_prod_type' (fun i j => R.mat i j)).symm
  have hsplit : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), R.mat p.1 p.2 =
      (∑ i : Fin n, R.mat i i) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        (R.mat p.1 p.2 + R.mat p.2 p.1)) := by
    let D : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 = p.2)
    let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
    let L : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
    have hDU : Disjoint D U := Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h2 h1
    have hDL : Disjoint D L := Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h2 h1.symm
    have hUL : Disjoint U L := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have huniv : (Finset.univ : Finset (Fin n × Fin n)) = D ∪ (U ∪ L) := by
      ext p
      simp only [D, U, L, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    conv_lhs => rw [huniv]
    rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hDU, hDL⟩),
      Finset.sum_union hUL]
    have hD : ∑ p ∈ D, R.mat p.1 p.2 = ∑ i : Fin n, R.mat i i := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro i _
        exact ⟨(i, i), by simp [D], rfl⟩
      · intro p hp
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp]
    have hL : ∑ p ∈ L, R.mat p.1 p.2 = ∑ p ∈ U, R.mat p.2 p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨(q.2, q.1), hq, rfl⟩
      · intro _ _; rfl
    rw [hD, hL, Finset.sum_add_distrib]
  have hoff : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      (R.mat p.1 p.2 + R.mat p.2 p.1) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    have hsym : R.mat p.2 p.1 = R.mat p.1 p.2 := by
      have h := congrFun (congrFun R.symm p.2) p.1
      simpa [Matrix.transpose_apply] using h.symm
    rw [hsym]
    exact zmod_two_add_self (R.mat p.1 p.2)
  rw [hprod, hsplit, hoff, add_zero] at hsum
  simpa [Matrix.trace] using hsum

/-- Every Rédei matrix of size `n ≥ 1` has rank at most `n - 1`. -/
theorem RedeiMatrix.rank_le_pred {n : ℕ} (hn : 0 < n) (R : RedeiMatrix n) :
    R.mat.rank ≤ n - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hker : allOnesVec n ∈ LinearMap.ker R.mat.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact R.mulVec_allOnes
  have hne : allOnesVec n ≠ 0 := by
    intro h0
    have h := congrFun h0 ⟨0, hn⟩
    simp [allOnesVec] at h
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker R.mat.mulVecLin) := by
    rw [Module.finrank_pos_iff]
    exact ⟨⟨allOnesVec n, hker⟩, 0, fun h0 => hne (congrArg Subtype.val h0)⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker R.mat.mulVecLin
  have hfin : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
  have hrank : R.mat.rank = Module.finrank (ZMod 2) (LinearMap.range R.mat.mulVecLin) := rfl
  omega

/-- The Rédei `4`-rank `n - 1 - rank(R)` for an `n × n` Rédei matrix (`n ≥ 1`). -/
noncomputable def redeiFourRank {n : ℕ} (R : RedeiMatrix n) : ℕ :=
  n - 1 - R.mat.rank

/-- Parametric `2 × 2` Rédei matrix over `𝔽₂`, determined by a single bit `b`. -/
def redeiTwoByTwo (b : ZMod 2) : RedeiMatrix 2 where
  mat := !![b, b; b, b]
  symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rowSumZero := by
    intro i
    fin_cases i <;> simp [zmod_two_add_self]

theorem redeiTwoByTwo_fourRank_one :
    redeiFourRank (redeiTwoByTwo 1) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : (redeiTwoByTwo 1).mat.rank ≤ 1 := (redeiTwoByTwo 1).rank_le_pred (by omega)
  have hne0 : (redeiTwoByTwo 1).mat *ᵥ ![1, 0] ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [redeiTwoByTwo, Matrix.mulVec, dotProduct] at h0
  have hpos : 0 < (redeiTwoByTwo 1).mat.rank := by
    rw [Matrix.rank, Module.finrank_pos_iff]
    exact ⟨⟨(redeiTwoByTwo 1).mat *ᵥ ![1, 0], ⟨![1, 0], rfl⟩⟩, 0,
      fun h0 => hne0 (congrArg Subtype.val h0)⟩
  have heq : (redeiTwoByTwo 1).mat.rank = 1 := by omega
  simp [redeiFourRank, heq]

theorem redeiTwoByTwo_fourRank_zero :
    redeiFourRank (redeiTwoByTwo 0) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmat : (redeiTwoByTwo 0).mat = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hr : (redeiTwoByTwo 0).mat.rank = 0 := by
    rw [hmat, Matrix.rank_zero]
  simp [redeiFourRank, hr]

/-- Parametric `3 × 3` Rédei matrix over `𝔽₂` with off-diagonal symbols `a, b, c`. -/
def redeiThreeByThree (a b c : ZMod 2) : RedeiMatrix 3 where
  mat := !![a + b, a, b; a, a + c, c; b, c, b + c]
  symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rowSumZero := by
    intro i
    rcases zmod_two_cases a with rfl | rfl <;>
      rcases zmod_two_cases b with rfl | rfl <;>
      rcases zmod_two_cases c with rfl | rfl <;>
      · revert i; decide

private lemma matrix_rank_ge_two (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (v₁ v₂ : Fin 3 → ZMod 2)
    (hlin : LinearIndependent (ZMod 2) ![M *ᵥ v₁, M *ᵥ v₂]) :
    2 ≤ M.rank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hspan : Submodule.span (ZMod 2) (Set.range ![M *ᵥ v₁, M *ᵥ v₂]) ≤
      LinearMap.range M.mulVecLin := by
    rw [Submodule.span_le]
    rintro w ⟨k, rfl⟩
    fin_cases k
    · exact ⟨v₁, rfl⟩
    · exact ⟨v₂, rfl⟩
  have hcard : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range ![M *ᵥ v₁, M *ᵥ v₂])) = 2 := by
    rw [finrank_span_eq_card hlin]
    simp
  have hmono := Submodule.finrank_mono hspan
  rw [hcard] at hmono
  exact hmono

private lemma matrix_rank_le_one (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (k₁ k₂ : Fin 3 → ZMod 2)
    (hk₁ : M *ᵥ k₁ = 0) (hk₂ : M *ᵥ k₂ = 0)
    (hlin : LinearIndependent (ZMod 2) ![k₁, k₂]) :
    M.rank ≤ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hspan : Submodule.span (ZMod 2) (Set.range ![k₁, k₂]) ≤
      LinearMap.ker M.mulVecLin := by
    rw [Submodule.span_le]
    rintro w ⟨i, rfl⟩
    fin_cases i
    · simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hk₁
    · simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hk₂
  have hcard : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range ![k₁, k₂])) = 2 := by
    rw [finrank_span_eq_card hlin]
    simp
  have hker2 : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
    have := Submodule.finrank_mono hspan
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hfin : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by simp
  have hr : M.rank = Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) := rfl
  omega

/-- Exact `4`-rank zero characterization for `3 × 3` Rédei matrices:
`r_4 = 0` iff at least two of the three off-diagonal symbols `a, b, c` are `1` (4 of 8 cases). -/
theorem redeiThreeByThree_fourRank_eq_zero_iff (a b c : ZMod 2) :
    redeiFourRank (redeiThreeByThree a b c) = 0 ↔
      a * b + a * c + b * c = 1 := by
  have hge : (redeiThreeByThree a b c).mat.rank = 2 ↔ a * b + a * c + b * c = 1 := by
    rcases zmod_two_cases a with rfl | rfl <;>
      rcases zmod_two_cases b with rfl | rfl <;>
      rcases zmod_two_cases c with rfl | rfl
    · -- (0,0,0) -> rank 0
      have h0 : (redeiThreeByThree 0 0 0).mat = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [h0, Matrix.rank_zero]
      decide
    · -- (0,0,1) -> rank 1
      have hle1 : (redeiThreeByThree 0 0 1).mat.rank ≤ 1 := by
        refine matrix_rank_le_one _ ![1, 0, 0] ![0, 1, 1] ?_ ?_ ?_
        · ext i; revert i; decide
        · ext i; revert i; decide
        · rw [Fintype.linearIndependent_iff]
          intro g hg i
          have h0 := congrFun hg 0
          have h1 := congrFun hg 1
          fin_cases i
          · simpa using h0
          · simpa using h1
      constructor
      · intro h; omega
      · intro h; exact absurd h (by decide)
    · -- (0,1,0) -> rank 1
      have hle1 : (redeiThreeByThree 0 1 0).mat.rank ≤ 1 := by
        refine matrix_rank_le_one _ ![0, 1, 0] ![1, 0, 1] ?_ ?_ ?_
        · ext i; revert i; decide
        · ext i; revert i; decide
        · rw [Fintype.linearIndependent_iff]
          intro g hg i
          have h0 := congrFun hg 0
          have h1 := congrFun hg 1
          fin_cases i
          · simpa using h1
          · simpa using h0
      constructor
      · intro h; omega
      · intro h; exact absurd h (by decide)
    · -- (0,1,1) -> rank 2
      have hge2 : 2 ≤ (redeiThreeByThree 0 1 1).mat.rank := by
        refine matrix_rank_ge_two _ ![1, 0, 0] ![0, 1, 0] ?_
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h0 := congrFun hg 0
        have h1 := congrFun hg 1
        simp [redeiThreeByThree] at h0 h1
        fin_cases i
        · exact h0
        · exact h1
      have hle2 := (redeiThreeByThree 0 1 1).rank_le_pred (by omega)
      constructor
      · intro _; decide
      · intro _; omega
    · -- (1,0,0) -> rank 1
      have hle1 : (redeiThreeByThree 1 0 0).mat.rank ≤ 1 := by
        refine matrix_rank_le_one _ ![0, 0, 1] ![1, 1, 0] ?_ ?_ ?_
        · ext i; revert i; decide
        · ext i; revert i; decide
        · rw [Fintype.linearIndependent_iff]
          intro g hg i
          have h0 := congrFun hg 0
          have h2 := congrFun hg 2
          fin_cases i
          · simpa using h2
          · simpa using h0
      constructor
      · intro h; omega
      · intro h; exact absurd h (by decide)
    · -- (1,0,1) -> rank 2
      have hge2 : 2 ≤ (redeiThreeByThree 1 0 1).mat.rank := by
        refine matrix_rank_ge_two _ ![1, 0, 0] ![0, 0, 1] ?_
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h0 := congrFun hg 0
        have h2 := congrFun hg 2
        simp [redeiThreeByThree] at h0 h2
        fin_cases i
        · exact h0
        · exact h2
      have hle2 := (redeiThreeByThree 1 0 1).rank_le_pred (by omega)
      constructor
      · intro _; decide
      · intro _; omega
    · -- (1,1,0) -> rank 2
      have hge2 : 2 ≤ (redeiThreeByThree 1 1 0).mat.rank := by
        refine matrix_rank_ge_two _ ![0, 1, 0] ![0, 0, 1] ?_
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h1 := congrFun hg 1
        have h2 := congrFun hg 2
        simp [redeiThreeByThree] at h1 h2
        fin_cases i
        · exact h1
        · exact h2
      have hle2 := (redeiThreeByThree 1 1 0).rank_le_pred (by omega)
      constructor
      · intro _; decide
      · intro _; omega
    · -- (1,1,1) -> rank 2
      have hge2 : 2 ≤ (redeiThreeByThree 1 1 1).mat.rank := by
        refine matrix_rank_ge_two _ ![1, 0, 0] ![0, 1, 0] ?_
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h0 := congrFun hg 0
        have h1 := congrFun hg 1
        simp [redeiThreeByThree] at h0 h1
        have hg1 : g 1 = 0 := by
          have : g 0 * (1 + 1) = 0 := by
            rw [zmod_two_add_self (1 : ZMod 2), mul_zero]
          simpa [this] using h0
        have hg0 : g 0 = 0 := by
          have : g 1 * (1 + 1) = 0 := by
            rw [zmod_two_add_self (1 : ZMod 2), mul_zero]
          simpa [this] using h1
        fin_cases i
        · exact hg0
        · exact hg1
      have hle2 := (redeiThreeByThree 1 1 1).rank_le_pred (by omega)
      constructor
      · intro _; decide
      · intro _; omega
  have hle := (redeiThreeByThree a b c).rank_le_pred (by omega)
  rw [redeiFourRank, ← hge]
  omega

/-- Abstract model of the narrow-vs-wide class group `2`-Sylow extension `G → H`
with obstruction class `κ ∈ ker(G → H)` satisfying `κ ∈ 2 • G`. -/
structure NarrowWideClassData (G : Type*) [AddCommGroup G] where
  obstruction : G
  inDouble : ∃ g : G, 2 • g = obstruction
  orderTwo : 2 • obstruction = 0

/-- If `G` has `4`-rank zero (`∀ g : G, 2 • g = 0`), then any narrow-vs-wide obstruction
class lying in `2 • G` must be trivial (`obstruction = 0`). -/
theorem fourRank_zero_forces_trivial_obstruction {G : Type*} [AddCommGroup G]
    (D : NarrowWideClassData G) (hr4 : ∀ g : G, 2 • g = 0) :
    D.obstruction = 0 := by
  rcases D.inDouble with ⟨g, hg⟩
  rw [← hg, hr4 g]

/-- Contrapositively, a non-trivial obstruction `κ ≠ 0` forces an element of exact order `4`. -/
theorem nontrivial_obstruction_forces_order_four_element {G : Type*} [AddCommGroup G]
    (D : NarrowWideClassData G) (hne : D.obstruction ≠ 0) :
    ∃ g : G, 2 • g ≠ 0 ∧ 4 • g = 0 := by
  rcases D.inDouble with ⟨g, hg⟩
  refine ⟨g, ?_, ?_⟩
  · rwa [hg]
  · calc
      4 • g = (2 * 2) • g := rfl
      _ = 2 • (2 • g) := mul_smul 2 2 g
      _ = 2 • D.obstruction := by rw [hg]
      _ = 0 := D.orderTwo

end TruthMines.NegativePellStevenhagen
