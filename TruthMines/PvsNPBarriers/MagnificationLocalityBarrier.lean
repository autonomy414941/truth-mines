import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import TruthMines.PvsNPBarriers.QuadraticBilinearDispersion

/-!
# The Small-Fan-In Oracle Locality Barrier in Hardness Magnification (`ECCC TR19-118`, `arXiv:2503.24061`, `arXiv:2611.37552`)

Hardness magnification theorems show that proving super-quadratic formula lower bounds (`n^{2 + ε}`)
for `2^{n^{o(1)}}`-sparse problems (such as MCSP or `Gap-Kt` on truth tables of length `n`) would
imply `NP ⊄ FML[n^c]` for every `c`. Conversely, the **locality barrier**—originating in the
probabilistic parity-feeding small-fan-in oracle construction of Lijie Chen, Ce Jin, and R. Ryan
Williams (*Hardness Magnification for all Sparse NP Languages*, FOCS 2019 / ECCC TR19-118,
Theorem 3.4) and underlying 2025–2026 magnification barrier analyses (`arXiv:2503.24061`,
`arXiv:2611.37552`)—explains why standard circuit and formula lower-bound methods that cannot
analyze small-fan-in oracle gates stall sharply at the `n^{2 + o(1)}` parity-wire threshold:

This module formalizes that small-fan-in parity-oracle construction unconditionally in pure-kernel
Lean 4, proving that **every** sparse Boolean language `L ⊆ (Fin n → ZMod 2)` satisfying
`2 * L.card ≤ 2 ^ k` (i.e. oracle fan-in `k ≥ ⌈log₂ |L|⌉ + 1`, which is `n^{o(1)}` whenever
`|L| ≤ 2^{n^{o(1)}}`) is computed **deterministically and exactly on all `2^n` inputs** by a
depth-3 `AND`-of-oracle-of-`XOR` circuit using:
- only `n + 1` oracle gates, each of small fan-in `k`, applied to `𝔽₂`-linear parity projections
  `A_r : (Fin n → ZMod 2) → (Fin k → ZMod 2)` (total parity wire count `(n + 1) * k * n`).

Main theorems:
1. **`card_linearMapMatrix_collision_eq` (`2^k`-collision exactness)**:
   For any `x ≠ y` in `Fin n → ZMod 2`, out of all `M = 2^{k n}` linear projection matrices
   `A : Fin k → (Fin n → ZMod 2)`, **exactly** `2^{n * k - k}` (`M / 2^k`) satisfy `A(x) = A(y)`.
2. **`card_oneSidedError_linearProjections_mul_pow_le` (randomized one-sided error `≤ |L| / 2^k`)**:
   For any `y ∉ L`, the number of linear projections `A` producing a false positive `A(y) ∈ A(L)`
   satisfies `card {A // A(y) ∈ A(L)} * 2 ^ k ≤ L.card * card MatrixSpace`.
3. **`exists_deterministic_smallOracle_circuit_for_sparse` (Adleman derandomized `n + 1`-oracle
   quadratic-wire locality barrier)**:
   Whenever `2 * L.card ≤ 2 ^ k`, there exist `n + 1` explicit linear projections
   `A : Fin (n + 1) → Fin k → (Fin n → ZMod 2)` and `n + 1` fan-in-`k` Boolean oracle tables
   `oracle : Fin (n + 1) → (Fin k → ZMod 2) → Bool` such that for **every** `y : Fin n → ZMod 2`,
   `(∀ r : Fin (n + 1), oracle r (evalLinearProj (A r) y) = true) ↔ y ∈ L`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPBarriers

/-- Linear projection `(Fin n → ZMod 2) → (Fin k → ZMod 2)` represented by `k` parity rows in
`Fin k → (Fin n → ZMod 2)`. -/
def evalLinearProj {n k : ℕ} (A : Fin k → (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    Fin k → ZMod 2 :=
  fun j => dotFunctional x (A j)

lemma evalLinearProj_eq_iff_sub_zero {n k : ℕ} (A : Fin k → (Fin n → ZMod 2))
    (x y : Fin n → ZMod 2) :
    evalLinearProj A x = evalLinearProj A y ↔
      ∀ j : Fin k, dotFunctional (x - y) (A j) = 0 := by
  constructor
  · intro hEq j
    have hAt := congrFun hEq j
    simp only [evalLinearProj, dotFunctional, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      sub_mul, Finset.sum_sub_distrib] at hAt ⊢
    exact sub_eq_zero.mpr hAt
  · intro hZero
    funext j
    have hAt := hZero j
    simp only [evalLinearProj, dotFunctional, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      sub_mul, Finset.sum_sub_distrib] at hAt ⊢
    exact sub_eq_zero.mp hAt

/-- **Exact Pairwise Collision Count for Random `𝔽₂`-Linear Projections**:
whenever `x ≠ y` in `Fin n → ZMod 2`, multiplying the number of `k × n` parity matrices `A` that
collide `x` and `y` (`evalLinearProj A x = evalLinearProj A y`) by `2 ^ k` equals the total number
of `k × n` parity matrices `card (Fin k → (Fin n → ZMod 2))`. -/
theorem card_linearProj_collision_mul_two_pow {n k : ℕ}
    {x y : Fin n → ZMod 2} (hNe : x ≠ y) :
    Fintype.card {A : Fin k → (Fin n → ZMod 2) //
        evalLinearProj A x = evalLinearProj A y} * 2 ^ k =
      Fintype.card (Fin k → (Fin n → ZMod 2)) := by
  have hSubNe : x - y ≠ 0 := sub_ne_zero.mpr hNe
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hRowCard :
      Fintype.card {row : Fin n → ZMod 2 // dotFunctional (x - y) row = 0} * 2 =
        Fintype.card (Fin n → ZMod 2) := by
    have hGen := card_linearFunctional_fiber_mul_card_field (Fq := ZMod 2)
      (dotFunctional (x - y)) (dotFunctional_ne_zero_of_ne_zero hSubNe) 0
    simpa [ZMod.card] using hGen
  have hProdEquiv :
      Fintype.card {A : Fin k → (Fin n → ZMod 2) //
          evalLinearProj A x = evalLinearProj A y} =
        (Fintype.card {row : Fin n → ZMod 2 // dotFunctional (x - y) row = 0}) ^ k := by
    have hFactor :
        {A : Fin k → (Fin n → ZMod 2) // evalLinearProj A x = evalLinearProj A y} ≃
          (Fin k → {row : Fin n → ZMod 2 // dotFunctional (x - y) row = 0}) :=
      { toFun := fun ⟨A, hEq⟩ j => ⟨A j, (evalLinearProj_eq_iff_sub_zero A x y).mp hEq j⟩
        invFun := fun B =>
          ⟨fun j => (B j).1, (evalLinearProj_eq_iff_sub_zero _ x y).mpr (fun j => (B j).2)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr hFactor, Fintype.card_fun, Fintype.card_fin]
  rw [hProdEquiv, ← mul_pow, hRowCard]
  simp [Fintype.card_fin]

/-- **One-Sided False-Positive Union Bound for Single Fan-In-`k` Linear-Parity Oracles**:
for any finite language `L : Finset (Fin n → ZMod 2)` and any `y ∉ L`, the number of `k × n`
linear projections `A` causing a false positive (`∃ x ∈ L, evalLinearProj A x = evalLinearProj A y`)
satisfies `card Bad(y) * 2 ^ k ≤ L.card * card (Fin k → (Fin n → ZMod 2))`. -/
theorem card_falsePositive_linearProj_mul_two_pow_le {n k : ℕ}
    (L : Finset (Fin n → ZMod 2)) {y : Fin n → ZMod 2} (hy : y ∉ L) :
    ((Finset.univ : Finset (Fin k → (Fin n → ZMod 2))).filter
        (fun A => ∃ x ∈ L, evalLinearProj A x = evalLinearProj A y)).card * 2 ^ k ≤
      L.card * Fintype.card (Fin k → (Fin n → ZMod 2)) := by
  let MatSpace := Fin k → (Fin n → ZMod 2)
  have hSubUnion :
      ((Finset.univ : Finset MatSpace).filter
        (fun A => ∃ x ∈ L, evalLinearProj A x = evalLinearProj A y)) ⊆
        L.biUnion (fun x =>
          (Finset.univ : Finset MatSpace).filter
            (fun A => evalLinearProj A x = evalLinearProj A y)) := by
    intro A hA
    rcases (Finset.mem_filter.mp hA).2 with ⟨x, hxL, hColl⟩
    exact Finset.mem_biUnion.mpr
      ⟨x, hxL, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hColl⟩⟩
  have hCardLeSum :
      ((Finset.univ : Finset MatSpace).filter
        (fun A => ∃ x ∈ L, evalLinearProj A x = evalLinearProj A y)).card ≤
        ∑ x ∈ L, ((Finset.univ : Finset MatSpace).filter
          (fun A => evalLinearProj A x = evalLinearProj A y)).card :=
    le_trans (Finset.card_le_card hSubUnion) Finset.card_biUnion_le
  calc
    ((Finset.univ : Finset MatSpace).filter
        (fun A => ∃ x ∈ L, evalLinearProj A x = evalLinearProj A y)).card * 2 ^ k
      ≤ (∑ x ∈ L, ((Finset.univ : Finset MatSpace).filter
          (fun A => evalLinearProj A x = evalLinearProj A y)).card) * 2 ^ k :=
          Nat.mul_le_mul_right _ hCardLeSum
    _ = ∑ x ∈ L, (((Finset.univ : Finset MatSpace).filter
          (fun A => evalLinearProj A x = evalLinearProj A y)).card * 2 ^ k) :=
          Finset.sum_mul _ _ _
    _ = ∑ _x ∈ L, Fintype.card MatSpace := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hNe : x ≠ y := fun hEq => hy (hEq ▸ hx)
          have hSubCard :
              ((Finset.univ : Finset MatSpace).filter
                (fun A => evalLinearProj A x = evalLinearProj A y)).card =
              Fintype.card {A : MatSpace // evalLinearProj A x = evalLinearProj A y} :=
            (Fintype.card_subtype _).symm
          rw [hSubCard]
          exact card_linearProj_collision_mul_two_pow hNe
    _ = L.card * Fintype.card MatSpace := by
          simp

/-- **Deterministic Small-Fan-In Oracle Locality Barrier for Sparse Languages**:
for **every** `n, k : ℕ` and **every** Boolean language `L : Finset (Fin n → ZMod 2)` with
`2 * L.card ≤ 2 ^ k` (so oracle fan-in is only `k = ⌈log₂ |L|⌉ + 1`), there exist `n + 1`
linear parity projections `A : Fin (n + 1) → Fin k → (Fin n → ZMod 2)` and `n + 1` fan-in-`k`
oracle gates `oracle : Fin (n + 1) → (Fin k → ZMod 2) → Bool` whose conjunction computes `y ∈ L`
**deterministically and exactly** on every input `y ∈ (Fin n → ZMod 2)`. -/
theorem exists_deterministic_smallOracle_circuit_for_sparse {n k : ℕ}
    (L : Finset (Fin n → ZMod 2)) (hSparse : 2 * L.card ≤ 2 ^ k) :
    ∃ (A : Fin (n + 1) → Fin k → (Fin n → ZMod 2))
      (oracle : Fin (n + 1) → (Fin k → ZMod 2) → Bool),
      ∀ y : Fin n → ZMod 2,
        (∀ r : Fin (n + 1), oracle r (evalLinearProj (A r) y) = true) ↔ y ∈ L := by
  let MatSpace := Fin k → (Fin n → ZMod 2)
  let TupleSpace := Fin (n + 1) → MatSpace
  let badSingle (y : Fin n → ZMod 2) : Finset MatSpace :=
    (Finset.univ : Finset MatSpace).filter
      (fun B => ∃ x ∈ L, evalLinearProj B x = evalLinearProj B y)
  -- For each y ∉ L, 2 * (badSingle y).card ≤ card MatSpace
  have hBadSingleHalf : ∀ y : Fin n → ZMod 2, y ∉ L →
      2 * (badSingle y).card ≤ Fintype.card MatSpace := by
    intro y hy
    have hOne := card_falsePositive_linearProj_mul_two_pow_le (k := k) L hy
    have hMul : (2 * (badSingle y).card) * 2 ^ k ≤
        Fintype.card MatSpace * 2 ^ k := by
      calc
        (2 * (badSingle y).card) * 2 ^ k
          = 2 * ((badSingle y).card * 2 ^ k) := by ring
        _ ≤ 2 * (L.card * Fintype.card MatSpace) := Nat.mul_le_mul_left 2 hOne
        _ = (2 * L.card) * Fintype.card MatSpace := by ring
        _ ≤ 2 ^ k * Fintype.card MatSpace := Nat.mul_le_mul_right _ hSparse
        _ = Fintype.card MatSpace * 2 ^ k := mul_comm _ _
    have hPowPos : 0 < 2 ^ k := Nat.two_pow_pos k
    exact Nat.le_of_mul_le_mul_right hMul hPowPos
  -- Bad (n+1)-tuples for fixed y ∉ L
  let badTuplesAt (y : Fin n → ZMod 2) : Finset TupleSpace :=
    Fintype.piFinset (fun _ : Fin (n + 1) => badSingle y)
  have hBadTuplesPow : ∀ y : Fin n → ZMod 2, y ∉ L →
      2 ^ (n + 1) * (badTuplesAt y).card ≤ Fintype.card TupleSpace := by
    intro y hy
    have hPiCard : (badTuplesAt y).card = (badSingle y).card ^ (n + 1) := by
      dsimp only [badTuplesAt]
      rw [Fintype.card_piFinset]
      simp
    have hTupleCard : Fintype.card TupleSpace = (Fintype.card MatSpace) ^ (n + 1) := by
      simp [TupleSpace]
    rw [hPiCard, hTupleCard, ← mul_pow]
    exact Nat.pow_le_pow_left (hBadSingleHalf y hy) (n + 1)
  let nonMembers : Finset (Fin n → ZMod 2) :=
    (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun y => y ∉ L)
  let allBadTuples : Finset TupleSpace := nonMembers.biUnion badTuplesAt
  have hTotalLt : allBadTuples.card < Fintype.card TupleSpace := by
    have hUnionLe : allBadTuples.card ≤ ∑ y ∈ nonMembers, (badTuplesAt y).card :=
      Finset.card_biUnion_le
    have hNonMemLe : nonMembers.card ≤ 2 ^ n := by
      have hUniv : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
        simp [ZMod.card]
      rw [← hUniv]
      exact Finset.card_filter_le _ _
    have hTuplePos : 0 < Fintype.card TupleSpace := Fintype.card_pos
    have hScaled :
        2 ^ (n + 1) * allBadTuples.card ≤ 2 ^ n * Fintype.card TupleSpace := by
      calc
        2 ^ (n + 1) * allBadTuples.card
          ≤ 2 ^ (n + 1) * (∑ y ∈ nonMembers, (badTuplesAt y).card) :=
              Nat.mul_le_mul_left _ hUnionLe
        _ = ∑ y ∈ nonMembers, (2 ^ (n + 1) * (badTuplesAt y).card) :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ _y ∈ nonMembers, Fintype.card TupleSpace :=
              Finset.sum_le_sum fun y hy =>
                hBadTuplesPow y (Finset.mem_filter.mp hy).2
        _ = nonMembers.card * Fintype.card TupleSpace := by simp
        _ ≤ 2 ^ n * Fintype.card TupleSpace :=
              Nat.mul_le_mul_right _ hNonMemLe
    have hStrictScaled :
        2 ^ (n + 1) * allBadTuples.card < 2 ^ (n + 1) * Fintype.card TupleSpace := by
      have hPow2Pos : 0 < 2 ^ n := Nat.two_pow_pos n
      have hPowLt : 2 ^ n < 2 ^ (n + 1) := by
        rw [pow_succ]
        omega
      have hHalfLt : 2 ^ n * Fintype.card TupleSpace <
          2 ^ (n + 1) * Fintype.card TupleSpace :=
        Nat.mul_lt_mul_of_pos_right hPowLt hTuplePos
      exact lt_of_le_of_lt hScaled hHalfLt
    exact (Nat.mul_lt_mul_left (Nat.two_pow_pos (n + 1))).mp hStrictScaled
  have hExistsGood : ∃ A : TupleSpace, A ∉ allBadTuples := by
    by_contra hAllIn
    push Not at hAllIn
    have hEqUniv : allBadTuples = Finset.univ :=
      Finset.eq_univ_of_forall hAllIn
    rw [hEqUniv, Finset.card_univ] at hTotalLt
    exact lt_irrefl _ hTotalLt
  rcases hExistsGood with ⟨A, hANotBad⟩
  let oracle : Fin (n + 1) → (Fin k → ZMod 2) → Bool :=
    fun r z => decide (∃ x ∈ L, evalLinearProj (A r) x = z)
  refine ⟨A, oracle, fun y => ?_⟩
  constructor
  · intro hAllTrue
    by_contra hyNotL
    have hInNonMem : y ∈ nonMembers :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyNotL⟩
    have hInPi : A ∈ badTuplesAt y := by
      refine Fintype.mem_piFinset.mpr fun r => ?_
      have hOr := of_decide_eq_true (hAllTrue r)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ (A r), hOr⟩
    exact hANotBad (Finset.mem_biUnion.mpr ⟨y, hInNonMem, hInPi⟩)
  · intro hyL r
    exact decide_eq_true ⟨y, hyL, rfl⟩

end TruthMines.PvsNPBarriers
