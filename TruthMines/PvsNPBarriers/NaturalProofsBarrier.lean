import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Constructive GGM Hybrid Reduction for Natural Proofs and Algebraic Hitting-Set Barriers

This module formalizes two machine-checked barriers to circuit lower-bound strategies for
$\mathrm{P}$ versus $\mathrm{NP}$:

1. **Constructive Goldreich–Goldwasser–Micali (GGM) $(2^n - 1)$-Hybrid Reduction for Natural Proofs**
   (Goldreich–Goldwasser–Micali, *J. ACM* 33(4), 1986; Razborov–Rudich, *J. Comput. System Sci.*
   55(1), 1997):
   - Constructs the depth-$n$ binary-tree pseudorandom function family `ggmPrf G n` on $(s + 1)$-bit
     seeds from any length-doubling candidate PRG `G : BitSeed s → BitSeed s × BitSeed s`.
   - Proves exact $(2^s)^{2^n}$ fiber uniformity (`card_projectBitZero_fiber`) of the depth-$n$ leaf
     seed-table projection onto all $2^{2^n}$ Boolean functions `BoolFun n`.
   - Formalizes syntactic single-oracle-call GGM tree hybrid contexts (`GgmHybridContext G n`),
     bounding their internal PRG evaluations by `2 ^ n - 2` (`ggmHybridPrgCalls_le`), and proves
     by structural tree induction (`ggm_hybrid_table_reduction`,
     `razborov_rudich_ggm_hybrid_reduction`) that every combinatorial property
     `C : Finset (BoolFun n)` useful against `ggmPrf G n` (`∀ k, ggmPrf G n k ∉ C`) yields an
     explicit single-call GGM hybrid distinguisher achieving single-step PRG advantage at least
     `|C| / ((2 ^ n - 1) * 2 ^ (2 ^ n))`.

2. **Algebraic Natural Proofs vs. Succinct Hitting-Set Equivalence and Moment-Curve Obstruction**
   (Forbes–Shpilka–Volk, *Theory Comput.* 14(1), 2018; Grochow–Kumar–Saks–Saraf, CCC 2017):
   - Proves `exists_algebraicNaturalProof_iff_not_hittingSet`: an algebraic natural proof in a
     meta-polynomial class `eqnClass` against a coefficient family `easyCoeffs` exists if and only
     if `easyCoeffs` fails to be a hitting set for `eqnClass`.
   - Proves `no_algebraicNaturalProof_of_momentCurve_points`: over any integral domain `K`, if
     `easyCoeffs` contains `D + 1` Kronecker moment-curve points `(t ^ w_0, ..., t ^ w_{N-1})`, no
     meta-polynomial `P` with nonzero Kronecker pullback of degree at most `D` can vanish on
     `easyCoeffs`.
-/

namespace TruthMines.PvsNPBarriers.NaturalProofs

universe u

open scoped BigOperators

/-! ## Section 1: Boolean Truth Tables, Seed Tables, and the GGM Binary Tree -/

/-- An `n`-bit Boolean input vector. -/
abbrev BoolVec (n : ℕ) := Fin n → Bool

/-- An `n`-input Boolean function (`2 ^ (2 ^ n)` functions in total). -/
abbrev BoolFun (n : ℕ) := BoolVec n → Bool

/-- A nonempty `(s + 1)`-bit cryptographic seed. -/
abbrev BitSeed (s : ℕ) := Fin (s + 1) → Bool

/-- Drops the leading bit of an `(n + 1)`-bit vector. -/
def tailBoolVec {n : ℕ} (x : BoolVec (n + 1)) : BoolVec n :=
  fun i => x i.succ

/-- Combines left (`x 0 = false`) and right (`x 0 = true`) depth-`n` seed tables into a
depth-`(n + 1)` seed table. -/
def mergeSeedTables {Seed : Type*} {n : ℕ}
    (tLeft tRight : BoolVec n → Seed) : BoolVec (n + 1) → Seed :=
  fun x => if x 0 then tRight (tailBoolVec x) else tLeft (tailBoolVec x)

/-- Depth-`0` seed tables are canonically equivalent to single seeds. -/
def seedTableZeroEquiv (Seed : Type*) : Seed ≃ (BoolVec 0 → Seed) where
  toFun s := fun _ => s
  invFun tbl := tbl Fin.elim0
  left_inv _ := rfl
  right_inv tbl := by
    funext x
    have hx : x = Fin.elim0 := by
      funext i
      exact i.elim0
    rw [hx]

/-- Depth-`(n + 1)` seed tables split bijectively into left and right depth-`n` seed tables. -/
def seedTableSuccEquiv (Seed : Type*) (n : ℕ) :
    (BoolVec (n + 1) → Seed) ≃ (BoolVec n → Seed) × (BoolVec n → Seed) where
  toFun tbl := (fun y => tbl (Fin.cons false y), fun y => tbl (Fin.cons true y))
  invFun p := mergeSeedTables p.1 p.2
  left_inv tbl := by
    funext x
    dsimp [mergeSeedTables]
    cases h : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [h]
      · intro j; rfl
    · simp only [↓reduceIte]
      congr 1
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [h]
      · intro j; rfl
  right_inv p := by
    rcases p with ⟨tL, tR⟩
    apply Prod.ext
    · funext y; rfl
    · funext y; rfl

/-- Goldreich–Goldwasser–Micali depth-`n` binary-tree seed evaluation driven by a length-doubling
generator `G : Seed → Seed × Seed`. -/
def ggmSeed {Seed : Type*} (G : Seed → Seed × Seed) :
    (n : ℕ) → Seed → BoolVec n → Seed
  | 0, root, _ => root
  | n + 1, root, x =>
      if x 0 then ggmSeed G n (G root).2 (tailBoolVec x)
      else ggmSeed G n (G root).1 (tailBoolVec x)

theorem ggmSeed_succ_eq_merge {Seed : Type*} (G : Seed → Seed × Seed)
    (n : ℕ) (root : Seed) :
    ggmSeed G (n + 1) root =
      mergeSeedTables (ggmSeed G n (G root).1) (ggmSeed G n (G root).2) := rfl

/-- Projects a leaf table of `(s + 1)`-bit seeds onto an `n`-input Boolean function by reading bit
`0` of each leaf seed. -/
def projectBitZero {s n : ℕ} (tbl : BoolVec n → BitSeed s) : BoolFun n :=
  fun x => tbl x 0

/-- The depth-`n` Goldreich–Goldwasser–Micali pseudorandom function family on `(s + 1)`-bit seeds. -/
def ggmPrf {s : ℕ} (G : BitSeed s → BitSeed s × BitSeed s)
    (n : ℕ) (root : BitSeed s) : BoolFun n :=
  projectBitZero (ggmSeed G n root)

/-! ## Section 2: Syntactic Single-Call GGM Tree Hybrid Contexts -/

/-- Explicit syntactic description of the `2 ^ n - 1` internal-node GGM hybrid reduction contexts.
Each context embeds a candidate pair `(r₀, r₁) : Seed × Seed` at one internal tree node, fills all
lexicographically earlier subtrees with fixed leaf tables and later subtrees with `ggmSeed`
evaluations, and produces a complete depth-`n` leaf table using at most `2 ^ n - 2` evaluations of
`G`. -/
inductive GgmHybridContext {Seed : Type u} (G : Seed → Seed × Seed) : ℕ → Type u where
  | root (n : ℕ) : GgmHybridContext G (n + 1)
  | left {n : ℕ} (rightSeed : Seed) (sub : GgmHybridContext G n) : GgmHybridContext G (n + 1)
  | right {n : ℕ} (leftTable : BoolVec n → Seed) (sub : GgmHybridContext G n) :
      GgmHybridContext G (n + 1)

/-- Evaluates a syntactic GGM hybrid context on a challenge seed pair `(a, b) : Seed × Seed`. -/
def evalGgmHybridContext {Seed : Type u} {G : Seed → Seed × Seed} :
    {n : ℕ} → GgmHybridContext G n → Seed → Seed → (BoolVec n → Seed)
  | _, .root n, a, b => mergeSeedTables (ggmSeed G n a) (ggmSeed G n b)
  | _, .left rR sub, a, b => mergeSeedTables (evalGgmHybridContext sub a b) (ggmSeed G _ rR)
  | _, .right tL sub, a, b => mergeSeedTables tL (evalGgmHybridContext sub a b)

/-- Total number of `G`-evaluations needed to construct the leaf table of `ctx` on `(a, b)`
(including fixed subtree expansions). -/
def ggmHybridPrgCalls {Seed : Type u} {G : Seed → Seed × Seed} :
    {n : ℕ} → GgmHybridContext G n → ℕ
  | _, .root n => 2 * (2 ^ n - 1)
  | _, .left (n := n) _ sub => ggmHybridPrgCalls sub + (2 ^ n - 1)
  | _, .right _ sub => ggmHybridPrgCalls sub

theorem ggmHybridPrgCalls_le {Seed : Type u} {G : Seed → Seed × Seed} :
    ∀ {n : ℕ} (ctx : GgmHybridContext G n), ggmHybridPrgCalls ctx ≤ 2 ^ n - 2
  | _, .root n => by
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      rw [ggmHybridPrgCalls, pow_succ]
      omega
  | _, .left (n := m) _ sub => by
      cases m with
      | zero => nomatch sub
      | succ k =>
          have ih := ggmHybridPrgCalls_le sub
          have hpow : 2 ≤ 2 ^ (k + 1) := by
            rw [pow_succ]
            have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            omega
          rw [ggmHybridPrgCalls, pow_succ]
          omega
  | _, .right (n := m) _ sub => by
      have ih := ggmHybridPrgCalls_le sub
      have hle : 2 ^ m - 2 ≤ 2 ^ (m + 1) - 2 := by
        rw [pow_succ]
        omega
      exact le_trans ih hle

/-! ## Section 3: Exact Rational Probabilities and Inductive `(2 ^ n - 1)`-Hybrid Telescope -/

/-- Acceptance probability of a seed-pair test `D` under the uniform distribution on
`Seed × Seed`. -/
def probUnifPair {Seed : Type*} [Fintype Seed] (D : Seed × Seed → Bool) : ℚ :=
  ((Finset.univ.filter (fun p : Seed × Seed => D p = true)).card : ℚ) /
    ((Fintype.card Seed : ℚ) * (Fintype.card Seed : ℚ))

/-- Acceptance probability of `D` on pseudorandom pairs `G s` for uniform `s : Seed`. -/
def probPrgOut {Seed : Type*} [Fintype Seed]
    (G : Seed → Seed × Seed) (D : Seed × Seed → Bool) : ℚ :=
  ((Finset.univ.filter (fun s : Seed => D (G s) = true)).card : ℚ) /
    (Fintype.card Seed : ℚ)

/-- Signed single-step PRG distinguishing advantage of `D` against `G`. -/
def prgSingleStepAdv {Seed : Type*} [Fintype Seed]
    (G : Seed → Seed × Seed) (D : Seed × Seed → Bool) : ℚ :=
  probUnifPair D - probPrgOut G D

/-- Acceptance probability of a depth-`n` leaf-table test `T` on a uniformly random leaf table. -/
def probUnifTable {Seed : Type*} [Fintype Seed] {n : ℕ}
    (T : (BoolVec n → Seed) → Bool) : ℚ :=
  ((Finset.univ.filter (fun tbl : BoolVec n → Seed => T tbl = true)).card : ℚ) /
    (Fintype.card (BoolVec n → Seed) : ℚ)

/-- Acceptance probability of a depth-`n` leaf-table test `T` on GGM trees `ggmSeed G n s`. -/
def probGgmTable {Seed : Type*} [Fintype Seed]
    (G : Seed → Seed × Seed) (n : ℕ) (T : (BoolVec n → Seed) → Bool) : ℚ :=
  ((Finset.univ.filter (fun s : Seed => T (ggmSeed G n s) = true)).card : ℚ) /
    (Fintype.card Seed : ℚ)

private lemma filter_card_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Bool) :
    (Finset.univ.filter (fun a : α => P (e a) = true)).card =
      (Finset.univ.filter (fun b : β => P b = true)).card := by
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ hEq
    exact e.injective hEq
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp [hb]

theorem probUnifTable_eq_probGgmTable_zero {Seed : Type*} [Fintype Seed]
    (G : Seed → Seed × Seed) (T : (BoolVec 0 → Seed) → Bool) :
    probUnifTable T = probGgmTable G 0 T := by
  unfold probUnifTable probGgmTable
  have hcard : Fintype.card (BoolVec 0 → Seed) = Fintype.card Seed :=
    Fintype.card_congr (seedTableZeroEquiv Seed).symm
  have hfilt :
      (Finset.univ.filter (fun s : Seed => T (ggmSeed G 0 s) = true)).card =
        (Finset.univ.filter (fun tbl : BoolVec 0 → Seed => T tbl = true)).card :=
    filter_card_equiv (seedTableZeroEquiv Seed) T
  rw [hcard, hfilt]

private lemma probUnifPair_eq_avg_right {Seed : Type*} [Fintype Seed]
    (D : Seed × Seed → Bool) :
    probUnifPair D =
      (∑ rR : Seed,
        ((Finset.univ.filter (fun rL : Seed => D (rL, rR) = true)).card : ℚ) /
          (Fintype.card Seed : ℚ)) / (Fintype.card Seed : ℚ) := by
  unfold probUnifPair
  have hcount :
      (Finset.univ.filter (fun p : Seed × Seed => D p = true)).card =
        ∑ rR : Seed, (Finset.univ.filter (fun rL : Seed => D (rL, rR) = true)).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
  rw [hcount, Nat.cast_sum, ← div_div, Finset.sum_div]

private lemma probUnifTable_succ_eq_avg_right {Seed : Type*} [Fintype Seed] {k : ℕ}
    (T : (BoolVec (k + 1) → Seed) → Bool) :
    probUnifTable T =
      (∑ tL : BoolVec k → Seed,
        probUnifTable (fun tR : BoolVec k → Seed => T (mergeSeedTables tL tR))) /
          (Fintype.card (BoolVec k → Seed) : ℚ) := by
  unfold probUnifTable
  let hEquiv := (seedTableSuccEquiv Seed k).symm
  have hCard :
      (Fintype.card (BoolVec (k + 1) → Seed) : ℚ) =
        (Fintype.card (BoolVec k → Seed) : ℚ) * (Fintype.card (BoolVec k → Seed) : ℚ) := by
    have hc : Fintype.card (BoolVec (k + 1) → Seed) =
        Fintype.card ((BoolVec k → Seed) × (BoolVec k → Seed)) :=
      Fintype.card_congr (seedTableSuccEquiv Seed k)
    rw [hc, Fintype.card_prod, Nat.cast_mul]
  have hFilt :
      (Finset.univ.filter (fun tbl : BoolVec (k + 1) → Seed => T tbl = true)).card =
        ∑ tL : BoolVec k → Seed,
          (Finset.univ.filter (fun tR : BoolVec k → Seed =>
            T (mergeSeedTables tL tR) = true)).card := by
    rw [← filter_card_equiv hEquiv T]
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    rfl
  rw [hCard, hFilt, Nat.cast_sum, ← div_div, Finset.sum_div]

private lemma avg_le_exists_elem {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) :
    ∃ a : α, (∑ x : α, f x) / (Fintype.card α : ℚ) ≤ f a := by
  have hne : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ f hne
  refine ⟨a, ?_⟩
  have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hpos]
  calc
    ∑ x : α, f x ≤ ∑ _x : α, f a := Finset.sum_le_sum (fun x hx => ha x hx)
    _ = f a * (Fintype.card α : ℚ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Constructive `(2 ^ (m + 1) - 1)`-Node GGM Tree Hybrid Lemma**:
For every depth `m + 1 ≥ 1` and every leaf-table distinguisher `T`, there is an explicit syntactic
single-call hybrid context `ctx : GgmHybridContext G (m + 1)` achieving single-step PRG advantage
at least `(probUnifTable T - probGgmTable G (m + 1) T) / (2 ^ (m + 1) - 1)`. -/
theorem ggm_hybrid_table_reduction {Seed : Type u} [Fintype Seed] [Nonempty Seed]
    (G : Seed → Seed × Seed) :
    ∀ (m : ℕ) (T : (BoolVec (m + 1) → Seed) → Bool),
      ∃ ctx : GgmHybridContext G (m + 1),
        probUnifTable T - probGgmTable G (m + 1) T ≤
          ((2 ^ (m + 1) - 1 : ℕ) : ℚ) *
            prgSingleStepAdv G (fun p => T (evalGgmHybridContext ctx p.1 p.2))
  | 0, T => by
      let rootZero : GgmHybridContext G 1 := GgmHybridContext.root 0
      refine ⟨rootZero, ?_⟩
      have hPrg :
          probPrgOut G (fun p => T (evalGgmHybridContext rootZero p.1 p.2)) =
            probGgmTable G 1 T := rfl
      have hUnif :
          probUnifPair (fun p : Seed × Seed => T (evalGgmHybridContext rootZero p.1 p.2)) =
            probUnifTable T := by
        unfold probUnifPair probUnifTable
        let e : Seed × Seed ≃ (BoolVec 1 → Seed) :=
          ((seedTableZeroEquiv Seed).prodCongr (seedTableZeroEquiv Seed)).trans
            (seedTableSuccEquiv Seed 0).symm
        have hCard : Fintype.card (BoolVec 1 → Seed) = Fintype.card Seed * Fintype.card Seed := by
          rw [← Fintype.card_prod]
          exact Fintype.card_congr e.symm
        have hFilt :
            (Finset.univ.filter (fun p : Seed × Seed =>
              T (evalGgmHybridContext rootZero p.1 p.2) = true)).card =
                (Finset.univ.filter (fun tbl : BoolVec 1 → Seed => T tbl = true)).card :=
          filter_card_equiv e T
        rw [hCard, Nat.cast_mul, hFilt]
      have hCoef : ((2 ^ (0 + 1) - 1 : ℕ) : ℚ) = 1 := by norm_num
      rw [hCoef, one_mul, prgSingleStepAdv, hUnif, hPrg]
  | m + 1, T => by
      let k := m + 1
      let ctxRoot : GgmHybridContext G (k + 1) := GgmHybridContext.root k
      let dRoot : Seed × Seed → Bool := fun p => T (evalGgmHybridContext ctxRoot p.1 p.2)
      let pZero : ℚ := probGgmTable G (k + 1) T
      let pOne : ℚ := probUnifPair dRoot
      let pTwo : ℚ :=
        (∑ rR : Seed,
          probUnifTable (fun tL : BoolVec k → Seed => T (mergeSeedTables tL (ggmSeed G k rR)))) /
            (Fintype.card Seed : ℚ)
      let pThree : ℚ := probUnifTable T

      -- Step 1: Root hybrid transition pOne - pZero = prgSingleStepAdv G dRoot.
      have hStepOne : pOne - pZero = prgSingleStepAdv G dRoot := rfl

      -- Step 2: Left-subtree hybrid transition pTwo - pOne via averaging over rR : Seed.
      have hpOneEq :
          pOne =
            (∑ rR : Seed,
              probGgmTable G k (fun tL : BoolVec k → Seed =>
                T (mergeSeedTables tL (ggmSeed G k rR)))) / (Fintype.card Seed : ℚ) := by
        exact probUnifPair_eq_avg_right dRoot
      have hDiffTwo :
          pTwo - pOne =
            (∑ rR : Seed,
              (probUnifTable (fun tL : BoolVec k → Seed =>
                  T (mergeSeedTables tL (ggmSeed G k rR))) -
                probGgmTable G k (fun tL : BoolVec k → Seed =>
                  T (mergeSeedTables tL (ggmSeed G k rR))))) / (Fintype.card Seed : ℚ) := by
        rw [hpOneEq, ← sub_div, Finset.sum_sub_distrib]
      obtain ⟨rStar, hrStar⟩ := avg_le_exists_elem (fun rR : Seed =>
        probUnifTable (fun tL : BoolVec k → Seed => T (mergeSeedTables tL (ggmSeed G k rR))) -
          probGgmTable G k (fun tL : BoolVec k → Seed => T (mergeSeedTables tL (ggmSeed G k rR))))
      obtain ⟨subL, hSubL⟩ :=
        ggm_hybrid_table_reduction G m (fun tL : BoolVec k → Seed =>
          T (mergeSeedTables tL (ggmSeed G k rStar)))
      let ctxL : GgmHybridContext G (k + 1) := GgmHybridContext.left rStar subL
      have hStepTwo :
          pTwo - pOne ≤
            ((2 ^ k - 1 : ℕ) : ℚ) *
              prgSingleStepAdv G (fun p => T (evalGgmHybridContext ctxL p.1 p.2)) := by
        rw [hDiffTwo]
        exact le_trans hrStar hSubL

      -- Step 3: Right-subtree hybrid transition pThree - pTwo via Fubini swap + averaging over tL.
      have hpTwoSwap :
          pTwo =
            (∑ tL : BoolVec k → Seed,
              probGgmTable G k (fun tR : BoolVec k → Seed => T (mergeSeedTables tL tR))) /
                (Fintype.card (BoolVec k → Seed) : ℚ) := by
        dsimp [pTwo, probUnifTable, probGgmTable]
        simp only [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
        rw [Finset.sum_comm]
        simp only [div_div]
        congr 1
        funext tL
        refine Finset.sum_congr rfl (fun rR _ => ?_)
        ring
      have hpThreeEq :
          pThree =
            (∑ tL : BoolVec k → Seed,
              probUnifTable (fun tR : BoolVec k → Seed => T (mergeSeedTables tL tR))) /
                (Fintype.card (BoolVec k → Seed) : ℚ) :=
        probUnifTable_succ_eq_avg_right T
      have hDiffThree :
          pThree - pTwo =
            (∑ tL : BoolVec k → Seed,
              (probUnifTable (fun tR : BoolVec k → Seed => T (mergeSeedTables tL tR)) -
                probGgmTable G k (fun tR : BoolVec k → Seed => T (mergeSeedTables tL tR)))) /
                  (Fintype.card (BoolVec k → Seed) : ℚ) := by
        rw [hpThreeEq, hpTwoSwap, ← sub_div, Finset.sum_sub_distrib]
      obtain ⟨tStar, htStar⟩ := avg_le_exists_elem (fun tL : BoolVec k → Seed =>
        probUnifTable (fun tR : BoolVec k → Seed => T (mergeSeedTables tL tR)) -
          probGgmTable G k (fun tR : BoolVec k → Seed => T (mergeSeedTables tL tR)))
      obtain ⟨subR, hSubR⟩ :=
        ggm_hybrid_table_reduction G m (fun tR : BoolVec k → Seed => T (mergeSeedTables tStar tR))
      let ctxR : GgmHybridContext G (k + 1) := GgmHybridContext.right tStar subR
      have hStepThree :
          pThree - pTwo ≤
            ((2 ^ k - 1 : ℕ) : ℚ) *
              prgSingleStepAdv G (fun p => T (evalGgmHybridContext ctxR p.1 p.2)) := by
        rw [hDiffThree]
        exact le_trans htStar hSubR

      -- Choose the best among {ctxRoot, ctxL, ctxR}.
      let advOf (c : GgmHybridContext G (k + 1)) : ℚ :=
        prgSingleStepAdv G (fun p => T (evalGgmHybridContext c p.1 p.2))
      let ctxMid : GgmHybridContext G (k + 1) :=
        if advOf ctxRoot ≤ advOf ctxL then ctxL else ctxRoot
      let ctxBest : GgmHybridContext G (k + 1) :=
        if advOf ctxMid ≤ advOf ctxR then ctxR else ctxMid
      have hRootLeMid : advOf ctxRoot ≤ advOf ctxMid := by
        dsimp [ctxMid]
        split_ifs with h
        · exact h
        · exact le_rfl
      have hLeftLeMid : advOf ctxL ≤ advOf ctxMid := by
        dsimp [ctxMid]
        split_ifs with h
        · exact le_rfl
        · exact le_of_not_ge h
      have hMidLeBest : advOf ctxMid ≤ advOf ctxBest := by
        dsimp [ctxBest]
        split_ifs with h
        · exact h
        · exact le_rfl
      have hRightLeBest : advOf ctxR ≤ advOf ctxBest := by
        dsimp [ctxBest]
        split_ifs with h
        · exact le_rfl
        · exact le_of_not_ge h
      have hRootLeBest : advOf ctxRoot ≤ advOf ctxBest := le_trans hRootLeMid hMidLeBest
      have hLeftLeBest : advOf ctxL ≤ advOf ctxBest := le_trans hLeftLeMid hMidLeBest

      have hSubNonneg : (0 : ℚ) ≤ ((2 ^ k - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      have hCoefSum :
          (1 : ℚ) + ((2 ^ k - 1 : ℕ) : ℚ) + ((2 ^ k - 1 : ℕ) : ℚ) =
            ((2 ^ (k + 1) - 1 : ℕ) : ℚ) := by
        have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have hNat : 1 + (2 ^ k - 1) + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
          rw [pow_succ 2 k]
          omega
        exact_mod_cast hNat

      refine ⟨ctxBest, ?_⟩
      calc
        pThree - pZero = (pOne - pZero) + (pTwo - pOne) + (pThree - pTwo) := by ring
        _ ≤ advOf ctxRoot + ((2 ^ k - 1 : ℕ) : ℚ) * advOf ctxL +
              ((2 ^ k - 1 : ℕ) : ℚ) * advOf ctxR := by
          have h1 : pOne - pZero ≤ advOf ctxRoot := le_of_eq hStepOne
          linarith [hStepTwo, hStepThree]
        _ ≤ advOf ctxBest + ((2 ^ k - 1 : ℕ) : ℚ) * advOf ctxBest +
              ((2 ^ k - 1 : ℕ) : ℚ) * advOf ctxBest := by
          have hL : ((2 ^ k - 1 : ℕ) : ℚ) * advOf ctxL ≤
              ((2 ^ k - 1 : ℕ) : ℚ) * advOf ctxBest :=
            mul_le_mul_of_nonneg_left hLeftLeBest hSubNonneg
          have hR : ((2 ^ k - 1 : ℕ) : ℚ) * advOf ctxR ≤
              ((2 ^ k - 1 : ℕ) : ℚ) * advOf ctxBest :=
            mul_le_mul_of_nonneg_left hRightLeBest hSubNonneg
          linarith
        _ = ((1 : ℚ) + ((2 ^ k - 1 : ℕ) : ℚ) + ((2 ^ k - 1 : ℕ) : ℚ)) * advOf ctxBest := by ring
        _ = ((2 ^ (k + 1) - 1 : ℕ) : ℚ) * advOf ctxBest := by rw [hCoefSum]

/-! ## Section 4: Uniform Bit-Zero Projection and Full Razborov–Rudich–GGM Theorem -/

/-- Splits an `(s + 1)`-bit seed into its bit-`0` output and `s`-bit suffix. -/
def bitSeedEquiv (s : ℕ) : BitSeed s ≃ Bool × (Fin s → Bool) where
  toFun seed := (seed 0, fun i => seed i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv seed := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    rcases p with ⟨b, rest⟩
    ext <;> simp

/-- Bijection factoring a leaf table of `(s + 1)`-bit seeds into its `projectBitZero` Boolean
function and an independent suffix table `BoolVec n → (Fin s → Bool)`. -/
def seedTableProjectEquiv (s n : ℕ) :
    (BoolVec n → BitSeed s) ≃ BoolFun n × (BoolVec n → (Fin s → Bool)) where
  toFun tbl := (projectBitZero tbl, fun x i => tbl x i.succ)
  invFun p := fun x => (bitSeedEquiv s).invFun (p.1 x, p.2 x)
  left_inv tbl := by
    funext x
    exact (bitSeedEquiv s).left_inv (tbl x)
  right_inv p := by
    rcases p with ⟨f, rest⟩
    ext x <;> simp [projectBitZero, bitSeedEquiv]

theorem card_boolFun (n : ℕ) : Fintype.card (BoolFun n) = 2 ^ (2 ^ n) := by
  simp [BoolFun, BoolVec]

/-- Every `n`-input Boolean truth table `f` has exact preimage size `(2 ^ s) ^ (2 ^ n)` under
`projectBitZero`. -/
theorem card_projectBitZero_fiber (s n : ℕ) (f : BoolFun n) :
    (Finset.univ.filter (fun tbl : BoolVec n → BitSeed s => projectBitZero tbl = f)).card =
      (2 ^ s) ^ (2 ^ n) := by
  let Rest := BoolVec n → (Fin s → Bool)
  have hCardRest : (Finset.univ : Finset Rest).card = (2 ^ s) ^ (2 ^ n) := by
    simp [Rest, BoolVec]
  rw [← hCardRest]
  symm
  refine Finset.card_bij (fun (r : Rest) _ => (seedTableProjectEquiv s n).symm (f, r)) ?_ ?_ ?_
  · intro r _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ((seedTableProjectEquiv s n) ((seedTableProjectEquiv s n).symm (f, r))).1 = f
    rw [Equiv.apply_symm_apply]
  · intro r₁ _ r₂ _ hEq
    have hPair := (seedTableProjectEquiv s n).symm.injective hEq
    exact congrArg Prod.snd hPair
  · intro tbl htbl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htbl
    refine ⟨((seedTableProjectEquiv s n) tbl).2, Finset.mem_univ _, ?_⟩
    have hPair : (f, ((seedTableProjectEquiv s n) tbl).2) = (seedTableProjectEquiv s n) tbl := by
      apply Prod.ext
      · exact htbl.symm
      · rfl
    rw [hPair, Equiv.symm_apply_apply]

theorem probUnifTable_projectBitZero_mem (s n : ℕ) (C : Finset (BoolFun n)) :
    probUnifTable (fun tbl : BoolVec n → BitSeed s => decide (projectBitZero tbl ∈ C)) =
      (C.card : ℚ) / (2 ^ (2 ^ n) : ℚ) := by
  unfold probUnifTable
  let Rest := BoolVec n → (Fin s → Bool)
  have hTotal :
      Fintype.card (BoolVec n → BitSeed s) = (2 ^ (2 ^ n)) * Fintype.card Rest := by
    rw [Fintype.card_congr (seedTableProjectEquiv s n), Fintype.card_prod, card_boolFun]
  have hFilt :
      (Finset.univ.filter (fun tbl : BoolVec n → BitSeed s =>
        decide (projectBitZero tbl ∈ C) = true)).card = C.card * Fintype.card Rest := by
    rw [← filter_card_equiv (seedTableProjectEquiv s n).symm
      (fun tbl => decide (projectBitZero tbl ∈ C))]
    have hProd :
        (Finset.univ.filter (fun p : BoolFun n × Rest =>
          decide (projectBitZero ((seedTableProjectEquiv s n).symm p) ∈ C) = true)) =
            C ×ˢ (Finset.univ : Finset Rest) := by
      ext ⟨f, r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      have hProj : projectBitZero ((seedTableProjectEquiv s n).symm (f, r)) = f := by
        change ((seedTableProjectEquiv s n) ((seedTableProjectEquiv s n).symm (f, r))).1 = f
        rw [Equiv.apply_symm_apply]
      rw [hProj, decide_eq_true_eq]
      simp
    rw [hProd, Finset.card_product, Finset.card_univ]
  have hRestPos : (Fintype.card Rest : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  rw [hTotal, hFilt, Nat.cast_mul, Nat.cast_mul]
  push_cast
  exact mul_div_mul_right (C.card : ℚ) ((2 : ℚ) ^ (2 ^ n)) hRestPos

theorem probGgmTable_eq_zero_of_useful {s n : ℕ}
    (G : BitSeed s → BitSeed s × BitSeed s) (C : Finset (BoolFun n))
    (hUseful : ∀ root : BitSeed s, ggmPrf G n root ∉ C) :
    probGgmTable G n (fun tbl : BoolVec n → BitSeed s => decide (projectBitZero tbl ∈ C)) = 0 := by
  unfold probGgmTable
  have hEmpty :
      (Finset.univ.filter (fun root : BitSeed s =>
        decide (projectBitZero (ggmSeed G n root) ∈ C) = true)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro root _
    simp [ggmPrf] at hUseful
    simp [hUseful root]
  rw [hEmpty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **Constructive Razborov–Rudich + Goldreich–Goldwasser–Micali Hybrid Theorem**:
For any length-doubling candidate PRG `G : BitSeed s → BitSeed s × BitSeed s`, any input length
`m + 1 ≥ 1`, and any combinatorial property `C : Finset (BoolFun (m + 1))` useful against
`ggmPrf G (m + 1)` (`∀ root, ggmPrf G (m + 1) root ∉ C`), there exists an explicit syntactic
single-call GGM tree hybrid context `ctx` using at most `2 ^ (m + 1) - 2` evaluations of `G` whose
single-step PRG distinguishing advantage satisfies
`(C.card : ℚ) / 2 ^ (2 ^ (m + 1)) ≤ (2 ^ (m + 1) - 1) * prgSingleStepAdv G D_ctx`. -/
theorem razborov_rudich_ggm_hybrid_reduction {s m : ℕ}
    (G : BitSeed s → BitSeed s × BitSeed s)
    (C : Finset (BoolFun (m + 1)))
    (hUseful : ∀ root : BitSeed s, ggmPrf G (m + 1) root ∉ C) :
    ∃ ctx : GgmHybridContext G (m + 1),
      ggmHybridPrgCalls ctx ≤ 2 ^ (m + 1) - 2 ∧
      (C.card : ℚ) / (2 ^ (2 ^ (m + 1)) : ℚ) ≤
        ((2 ^ (m + 1) - 1 : ℕ) : ℚ) *
          prgSingleStepAdv G
            (fun p => decide (projectBitZero (evalGgmHybridContext ctx p.1 p.2) ∈ C)) := by
  let T : (BoolVec (m + 1) → BitSeed s) → Bool := fun tbl => decide (projectBitZero tbl ∈ C)
  obtain ⟨ctx, hAdv⟩ := ggm_hybrid_table_reduction G m T
  refine ⟨ctx, ggmHybridPrgCalls_le ctx, ?_⟩
  have hUnif := probUnifTable_projectBitZero_mem s (m + 1) C
  have hGgm := probGgmTable_eq_zero_of_useful G C hUseful
  dsimp [T] at hAdv
  rw [hUnif, hGgm, sub_zero] at hAdv
  exact hAdv

/-! ## Section 5: Algebraic Natural Proofs vs. Succinct Hitting Sets (Forbes–Shpilka–Volk) -/

/-- Coefficient vector space of `N` monomials over `K`. -/
abbrev CoeffSpace (N : ℕ) (K : Type*) := Fin N → K

/-- `P` is an algebraic `eqnClass`-natural proof against `easyCoeffs` if `P ∈ eqnClass` is a
nonzero meta-polynomial vanishing on every coefficient vector in `easyCoeffs`. -/
def IsAlgebraicNaturalProof {N : ℕ} {K : Type*} [CommSemiring K]
    (eqnClass : Set (MvPolynomial (Fin N) K))
    (easyCoeffs : Set (CoeffSpace N K))
    (P : MvPolynomial (Fin N) K) : Prop :=
  P ∈ eqnClass ∧ P ≠ 0 ∧ ∀ c ∈ easyCoeffs, MvPolynomial.eval c P = 0

/-- `H` is a hitting set for `eqnClass` if every nonzero meta-polynomial `P ∈ eqnClass` evaluates
to a nonzero value at some point `c ∈ H`. -/
def IsHittingSetFor {N : ℕ} {K : Type*} [CommSemiring K]
    (H : Set (CoeffSpace N K))
    (eqnClass : Set (MvPolynomial (Fin N) K)) : Prop :=
  ∀ P ∈ eqnClass, P ≠ 0 → ∃ c ∈ H, MvPolynomial.eval c P ≠ 0

/-- **Forbes–Shpilka–Volk / Grochow–Kumar–Saks–Saraf Equivalence**:
An algebraic `eqnClass`-natural proof against `easyCoeffs` exists if and only if `easyCoeffs` is
not a hitting set for `eqnClass`. -/
theorem exists_algebraicNaturalProof_iff_not_hittingSet {N : ℕ} {K : Type*} [CommSemiring K]
    (eqnClass : Set (MvPolynomial (Fin N) K))
    (easyCoeffs : Set (CoeffSpace N K)) :
    (∃ P, IsAlgebraicNaturalProof eqnClass easyCoeffs P) ↔
      ¬ IsHittingSetFor easyCoeffs eqnClass := by
  constructor
  · rintro ⟨P, hMem, hNe, hVan⟩ hHit
    obtain ⟨c, hc, hEvalNe⟩ := hHit P hMem hNe
    exact hEvalNe (hVan c hc)
  · intro hNotHit
    by_contra hNoProof
    apply hNotHit
    intro P hMem hNe
    by_contra hAllZero
    apply hNoProof
    refine ⟨P, hMem, hNe, fun c hc => ?_⟩
    by_contra hNeZero
    exact hAllZero ⟨c, hc, hNeZero⟩

/-- Kronecker univariate pullback sending meta-variable `X i` to `T ^ (weights i)`. -/
noncomputable def kroneckerPullback {N : ℕ} {K : Type*} [CommSemiring K]
    (weights : Fin N → ℕ) : MvPolynomial (Fin N) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X ^ weights i)

/-- Moment-curve coefficient vector `(t ^ (weights 0), ..., t ^ (weights (N - 1)))`. -/
def momentPoint {N : ℕ} {K : Type*} [CommSemiring K]
    (weights : Fin N → ℕ) (t : K) : CoeffSpace N K :=
  fun i => t ^ weights i

theorem eval_momentPoint_eq_eval_kroneckerPullback {N : ℕ} {K : Type*} [CommSemiring K]
    (weights : Fin N → ℕ) (t : K) (P : MvPolynomial (Fin N) K) :
    MvPolynomial.eval (momentPoint weights t) P = (kroneckerPullback weights P).eval t := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [kroneckerPullback]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, kroneckerPullback, momentPoint]

/-- **Moment-Curve Hitting-Set Obstruction to Algebraic Natural Proofs**:
Over any integral domain `K`, if `easyCoeffs` contains `D + 1` distinct moment-curve points
`momentPoint weights t` (`t ∈ S`, `D + 1 ≤ S.card`), then no meta-polynomial `P` whose Kronecker
pullback `kroneckerPullback weights P` is nonzero of degree at most `D` can vanish on `easyCoeffs`. -/
theorem no_algebraicNaturalProof_of_momentCurve_points
    {N D : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (weights : Fin N → ℕ)
    (eqnClass : Set (MvPolynomial (Fin N) K))
    (easyCoeffs : Set (CoeffSpace N K))
    (S : Finset K)
    (hCard : D + 1 ≤ S.card)
    (hSub : ∀ t ∈ S, momentPoint weights t ∈ easyCoeffs)
    {P : MvPolynomial (Fin N) K}
    (hNonzero : kroneckerPullback weights P ≠ 0)
    (hDeg : (kroneckerPullback weights P).natDegree ≤ D) :
    ¬ IsAlgebraicNaturalProof eqnClass easyCoeffs P := by
  classical
  rintro ⟨_, _, hVanish⟩
  have hSubRoots : S.val ⊆ (kroneckerPullback weights P).roots := by
    intro t ht
    rw [Polynomial.mem_roots hNonzero, Polynomial.IsRoot.def,
      ← eval_momentPoint_eq_eval_kroneckerPullback]
    exact hVanish (momentPoint weights t) (hSub t ht)
  have hLe : S.val ≤ (kroneckerPullback weights P).roots :=
    (Multiset.le_iff_subset S.nodup).2 hSubRoots
  have hCardLe : S.card ≤ (kroneckerPullback weights P).natDegree :=
    le_trans (Multiset.card_le_card hLe) (Polynomial.card_roots' _)
  omega

end TruthMines.PvsNPBarriers.NaturalProofs
