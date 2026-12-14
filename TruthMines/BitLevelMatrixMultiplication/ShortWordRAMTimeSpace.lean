import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import TruthMines.BitLevelMatrixMultiplication.UniformWordRAMSolver

/-!
# Short-Word-RAM Matrix-Multiplication Lower Bounds with Bit-Shifts and Branching

In `UniformAndShortWordRAM.lean`, 2-adic LSB symbolic circuit extraction proved an `Ω(n²)` nonlinear
instruction lower bound for **shift-free** straight-line Word-RAM programs at arbitrary word length
`W ≥ 1`. Once variable bit-shifts (`shl`, `shr`) and data-dependent conditional branches (`bltz`)
are both available (`StdInstr` / `execStd`), 2-adic LSB projection collapses and linear word length
`W = Θ(n log n)` solves `IntMatMulProblem` in `O(n²)` steps using `O(n)` workspace words
(`intMatMulProblem_solvedInTimeLinearWordStd_two` in `UniformWordRAMSolver.lean`).

This module establishes unconditional **time–workspace–word-length lower bounds** for the **full
transdichotomous `BitVec W` Word RAM (`StdInstr` / `execStd`, allowing arbitrary `shl`, `shr`,
`udiv`, `mul`, `bitAnd`, `bitOr`, `bitXor`, indirect `load`/`store`, and `bltz` branching)** under
read-only-input, write-once-output workspace execution (`IntMatMulSolvedByStdWorkspace`). This
adapts the classical time–space product paradigm for Boolean matrix multiplication (Abrahamson,
*J. Comput. System Sci.* 43(2):269–289, 1991; cf. Beame–Kornerup–Whitmeyer, `arXiv:2401.05321`,
2025/2026, in the branching-program / cell-probe framework) directly to concrete indirect-addressing
two's-complement `BitVec W` `StdInstr` semantics — plugging the zero-initialized unwritten-output
loophole via `card_dense_prod_of_noZeroRow` and eliminating any `log t` factor via
continuation-passing `runEpochTree` (see `UnrestrictedWorkspaceAndGateElimination.lean` for removing
the fixed-workspace and write-once-output restrictions on full `Int → BitVec W` memory and for
uniform fixed-program workspace witnesses):

1. **`𝔽₂` Submatrix Birigidity & Dense-Product Matrix Pair Counting
   (`card_linear_fiber_of_rowIndep`, `card_not_biRigid_le`, `two_pow_lt_six_mul_goodRigidPairs`)**:
   For all `n ≥ 32` and `g = n / 16`, strictly more than `1 / 6` of all binary matrix pairs
   `(A, B) ∈ M_n(𝔽₂)²` simultaneously have both `A` and `B` `(g, g)`-birigid (every `r × w`
   submatrix and transposed submatrix with `r ≤ g` and `w ≥ n - g` has full rank `r`) and at least
   `⌈n² / 4⌉` nonzero product entries `(A * B)_{i,j} = 1` (plugging the zero-initialized memory
   loophole where unwritten output cells default to `0`).

2. **Adaptive Decision-Tree Disjoint-Cylinder Partition & Multi-Column Rigidity Bound
   (`InputTree`, `inputTree_bad_card_le`, `cylinder_biRigid_agree_le`)**:
   Even with adaptive `bltz` branching and indirect `load`/`store`, any `τ`-step epoch starting from
   a fixed `(pc₀, w₀ : Work → BitVec W)` snapshot compiles into an adaptive query tree of depth at
   most `2 τ`, whose leaves partition `{0, 1}^{2 n²}` into **pairwise disjoint** input cylinders. On
   every leaf cylinder writing `k ≥ 96 r` distinct output cells with `2 τ ≤ (g + 1) ⌊√(k / 2)⌋`,
   heavy/light row-column Markov splitting plus column-by-column Walsh–Hadamard fiber counting
   bounds the birigid agreement fraction by `2 ^ (-r)`.

3. **Master Shift + Branching Word-RAM Time–Space Lower Bound & Short-Word-RAM Separations
   (`intMatMul_solvedByStd_steps_ge_sq`, `shortWordRAM_shift_branch_time_space_lower`,
   `uniform_shortWordRAM_bounded_workspace_rpow_lower`,
   `uniform_shortWordRAM_linear_workspace_rpow_lower`)**:
   - Every `StdInstr` program solving `{0, 1}` `IntMatMulProblem` (even without workspace bounds)
     requires `n ^ 2 + 1 ≤ t` steps.
   - Every `StdInstr` program `P` solving `{0, 1}` `IntMatMulProblem` in `t` steps with workspace
     `Work : Finset Int` at word length `W ≥ 1` (`n ≥ 32`) satisfies
     `n ^ 6 ≤ 18939904 * t ^ 2 * (Work.card * W + Nat.log2 (P.length + 1) + 4)` (with no `log t`
     factor on the right-hand side), and for every uniform `P`
     (`n ≥ max 32 (P.length + 1)`, `W ≥ Nat.log2 n + 1`),
     `n ^ 6 ≤ 18939904 * t ^ 2 * ((Work.card + 5) * W)`.
   - On the short-word schedule `W(n) = max (6 (⌊log₂ n⌋ + 1)) ⌈n^γ (⌊log₂ n⌋ + 1)⌉`:
     * With `O(1)` workspace words (`Work.card ≤ S₀`), `(n : ℝ) ^ (6 - γ) ≤ C · (⌊log₂ n⌋ + 1) · t²`
       (giving `t = Ω(n^{3 - γ / 2} / √(log n))`, hence `Ω(n³ / √(log n))` at `W = Θ(log n)` and
       `≥ Ω(n^{17/6} / √(log n))` across `0 ≤ γ ≤ 1 / 3`), matching the cubic time exponent `3` up
       to the `√(log n)` factor at `γ = 0` via both per-`n` `cubicTwoRegWorkspaceProg`
       (`Work.card = 2`, `t = 2 n³ + 2 n² + 1`) and the single fixed uniform
       `uniformCubicMatMulProg` (`Work.card = 15`, `t = O(n³)` at `shortWordSchedule γ n` in
       `UnrestrictedWorkspaceAndGateElimination.lean`).
     * With `O(n)` workspace words (`Work.card ≤ C_S * n`),
       `(n : ℝ) ^ (5 - γ) ≤ C · (⌊log₂ n⌋ + 1) · t²` for all `0 ≤ γ ≤ 1` (giving
       `t = Ω(n^{5 / 2 - γ / 2} / √(log n))`, strictly superquadratic throughout `0 ≤ γ < 1`),
       while at the `γ = 1` (`W = Θ(n log n)`) endpoint combining with the universal output-writing
       lower bound `n ^ 2 + 1 ≤ t` (`intMatMul_solvedByStd_steps_ge_sq`) closes the `1 / √(log n)`
       factor to yield `t = Θ(n²)` up to a constant word-length factor relative to
       `shortWordSchedule 1 n = n (⌊log₂ n⌋ + 1)` (`n ≥ 6`), achieved both by per-`(n, S)`
       `quadraticPackedMatMulProg` (`Work.card = 2 n + 5`, `t = 9 n² + 4 n + 4`,
       `W ≥ (2 n - 1) S + 1`) and by the single fixed uniform `uniformQuadraticMatMulProg κ`
       (`Work.card = 4 n + 100`, `t = 100 n² + 100`, `W ≥ (4 κ + 12) n (⌊log₂ n⌋ + 1)` in
       `UnrestrictedWorkspaceAndGateElimination.lean`).
-/

set_option autoImplicit false

namespace TruthMines.BitLevelMatrixMultiplication

open scoped BigOperators
open TruthMines.Core.ComputationalModels.WordRAM

attribute [local instance] Classical.propDecidable

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [inst1 : DecidablePred p] [inst2 : DecidablePred fun x => ¬ p x] :
    (@Finset.filter α p inst1 s).card + (@Finset.filter α (fun x => ¬ p x) inst2 s).card =
      s.card := by
  let s1 := @Finset.filter α p inst1 s
  let s2 := @Finset.filter α (fun x => ¬ p x) inst2 s
  have hdisj : Disjoint s1 s2 :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s1 ∪ s2 = s := by
    ext x
    simp only [Finset.mem_union, s1, s2, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-! ## Section 1: Pure-`ℤ` Walsh–Hadamard Linear Fiber Counting and `𝔽₂` Submatrix Birigidity -/

private def chi2 (x : ZMod 2) : ℤ :=
  if x = 0 then 1 else -1

private lemma chi2_zero : chi2 0 = 1 := rfl

private lemma chi2_add (x y : ZMod 2) : chi2 (x + y) = chi2 x * chi2 y := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma chi2_neg (x : ZMod 2) : chi2 (-x) = chi2 x := by
  fin_cases x <;> rfl

private lemma chi2_sub (x y : ZMod 2) : chi2 (x - y) = chi2 x * chi2 y := by
  rw [sub_eq_add_neg, chi2_add, chi2_neg]

private lemma chi2_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    chi2 (∑ a ∈ s, f a) = ∏ a ∈ s, chi2 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi2_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, chi2_add, Finset.prod_insert ha, ih]

private lemma sum_chi2_mul (a : ZMod 2) :
    (∑ b : ZMod 2, chi2 (a * b)) = if a = 0 then 2 else 0 := by
  fin_cases a <;> decide

private lemma sum_pi_chi2 {α : Type*} [Fintype α] [DecidableEq α] (w : α → ZMod 2) :
    (∑ c : α → ZMod 2, ∏ a : α, chi2 (c a * w a)) =
      if w = 0 then (2 : ℤ) ^ Fintype.card α else 0 := by
  have hprod :
      (∑ c : α → ZMod 2, ∏ a : α, chi2 (c a * w a)) =
        ∏ a : α, ∑ b : ZMod 2, chi2 (w a * b) := by
    rw [← Fintype.prod_sum (fun a b => chi2 (b * w a))]
    refine Finset.prod_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
  rw [hprod]
  by_cases hw : w = 0
  · subst hw
    simp [chi2_zero]
  · simp only [hw, ↓reduceIte]
    have hex : ∃ a : α, w a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (funext hall)
    rcases hex with ⟨a₀, ha₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [sum_chi2_mul, ha₀])

/-- Exact fiber cardinality of a row-independent `U × V` linear system over `𝔽₂ = ZMod 2` when
coordinates outside `V` are fixed to `y₀`. -/
theorem card_linear_fiber_of_rowIndep {n : ℕ} (U V : Finset (Fin n))
    (M : Fin n → Fin n → ZMod 2) (y₀ q : Fin n → ZMod 2)
    (hInd : ∀ c : Fin n → ZMod 2, (∀ u ∈ V, ∑ i ∈ U, c i * M i u = 0) → ∀ i ∈ U, c i = 0) :
    2 ^ U.card *
      (Finset.univ.filter fun b : Fin n → ZMod 2 =>
        (∀ u ∉ V, b u = y₀ u) ∧ ∀ i ∈ U, (∑ u : Fin n, M i u * b u) = q i).card =
      2 ^ V.card := by
  let t : U → ZMod 2 := fun i => q i.1 - ∑ u ∈ Vᶜ, M i.1 u * y₀ u
  let S_fib : Finset (V → ZMod 2) :=
    Finset.univ.filter fun v : V → ZMod 2 => ∀ i : U, (∑ u : V, M i.1 u.1 * v u) = t i
  have hbij :
      (Finset.univ.filter fun b : Fin n → ZMod 2 =>
        (∀ u ∉ V, b u = y₀ u) ∧ ∀ i ∈ U, (∑ u : Fin n, M i u * b u) = q i).card =
      S_fib.card := by
    refine Finset.card_bij
      (fun (b : Fin n → ZMod 2) _ => fun u : V => b u.1)
      (fun b hb => ?_)
      (fun b₁ hb₁ b₂ hb₂ hEq => ?_)
      (fun v hv => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [S_fib, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have hsplit :
          (∑ u : Fin n, M i.1 u * b u) =
            (∑ u ∈ V, M i.1 u * b u) + ∑ u ∈ Vᶜ, M i.1 u * y₀ u := by
        rw [← Finset.sum_add_sum_compl V (fun u => M i.1 u * b u)]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [hb.1 u (Finset.mem_compl.mp hu)]
      have hV : (∑ u : V, M i.1 u.1 * b u.1) = ∑ u ∈ V, M i.1 u * b u :=
        Finset.sum_coe_sort V (fun u => M i.1 u * b u)
      change (∑ u : V, M i.1 u.1 * b u.1) = t i
      dsimp only [t]
      rw [hV, ← hb.2 i.1 i.2, hsplit, add_sub_cancel_right]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      ext u
      by_cases hu : u ∈ V
      · exact congrFun hEq ⟨u, hu⟩
      · rw [hb₁.1 u hu, hb₂.1 u hu]
    · simp only [S_fib, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      let b : Fin n → ZMod 2 := fun u => if hu : u ∈ V then v ⟨u, hu⟩ else y₀ u
      refine ⟨b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun u hu => by simp [b, hu], fun i hi => ?_⟩
        rw [← Finset.sum_add_sum_compl V (fun u => M i u * b u)]
        have h1 : (∑ u ∈ V, M i u * b u) = ∑ u : V, M i u.1 * v u := by
          rw [← Finset.sum_coe_sort V (fun u => M i u * b u)]
          refine Finset.sum_congr rfl fun u _ => by simp [b, u.2]
        have h2 : (∑ u ∈ Vᶜ, M i u * b u) = ∑ u ∈ Vᶜ, M i u * y₀ u := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hun : u ∉ V := Finset.mem_compl.mp hu
          simp [b, hun]
        rw [h1, h2, hv ⟨i, hi⟩]
        dsimp [t]
        exact sub_add_cancel _ _
      · ext u; simp [b, u.2]
  rw [hbij]
  suffices hZ : ((2 : ℤ) ^ U.card) * (S_fib.card : ℤ) = (2 : ℤ) ^ V.card by
    exact_mod_cast hZ
  have hcount :
      ((2 : ℤ) ^ U.card) * (S_fib.card : ℤ) =
        ∑ v : V → ZMod 2, ∑ c : U → ZMod 2,
          ∏ i : U, chi2 (c i * ((∑ u : V, M i.1 u.1 * v u) - t i)) := by
    have hcardU : Fintype.card U = U.card := Fintype.card_coe U
    have hrhs :
        (∑ v : V → ZMod 2, ∑ c : U → ZMod 2,
            ∏ i : U, chi2 (c i * ((∑ u : V, M i.1 u.1 * v u) - t i))) =
          ∑ v : V → ZMod 2, if v ∈ S_fib then (2 : ℤ) ^ U.card else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [sum_pi_chi2, hcardU]
      have hiff : ((fun i : U => (∑ u : V, M i.1 u.1 * v u) - t i) = 0) ↔ v ∈ S_fib := by
        simp [funext_iff, S_fib, sub_eq_zero]
      by_cases h : v ∈ S_fib
      · have h0 : (fun i : U => (∑ u : V, M i.1 u.1 * v u) - t i) = 0 := hiff.mpr h
        simp only [h0, h, ↓reduceIte]
      · have h0 : ¬ ((fun i : U => (∑ u : V, M i.1 u.1 * v u) - t i) = 0) := mt hiff.mp h
        simp only [h0, h, ↓reduceIte]
    rw [hrhs, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcount, Finset.sum_comm]
  have hterm : ∀ c : U → ZMod 2,
      (∑ v : V → ZMod 2, ∏ i : U, chi2 (c i * ((∑ u : V, M i.1 u.1 * v u) - t i))) =
        (∏ i : U, chi2 (c i * t i)) *
          if (fun u : V => ∑ i : U, c i * M i.1 u.1) = 0 then (2 : ℤ) ^ V.card else 0 := by
    intro c
    have hcardV : Fintype.card V = V.card := Fintype.card_coe V
    have hfactor : ∀ v : V → ZMod 2,
        (∏ i : U, chi2 (c i * ((∑ u : V, M i.1 u.1 * v u) - t i))) =
          (∏ i : U, chi2 (c i * t i)) *
            ∏ u : V, chi2 (v u * ∑ i : U, c i * M i.1 u.1) := by
      intro v
      have h1 : ∀ i : U,
          chi2 (c i * ((∑ u : V, M i.1 u.1 * v u) - t i)) =
            chi2 (c i * t i) * ∏ u : V, chi2 (c i * M i.1 u.1 * v u) := by
        intro i
        rw [mul_sub, chi2_sub, mul_comm (chi2 _), Finset.mul_sum, chi2_sum]
        congr 1
        refine Finset.prod_congr rfl fun u _ => by ring_nf
      simp_rw [h1]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [← chi2_sum]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum, sum_pi_chi2, hcardV]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (0 : U → ZMod 2)]
  · have hzero_fn : (fun _u : V => ∑ i : U, (0 : U → ZMod 2) i * M i.1 _u.1) = 0 := by
      ext u; simp
    have hprod1 : (∏ i : U, chi2 ((0 : U → ZMod 2) i * t i)) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [chi2_zero]
    rw [hprod1, one_mul]
    simp only [hzero_fn, ↓reduceIte]
  · intro c _ hc0
    have hnot0 : (fun u : V => ∑ i : U, c i * M i.1 u.1) ≠ 0 := by
      intro hzero
      apply hc0
      ext i
      let c_ext : Fin n → ZMod 2 := fun r => if hr : r ∈ U then c ⟨r, hr⟩ else 0
      have h1 : ∀ u ∈ V, ∑ r ∈ U, c_ext r * M r u = 0 := by
        intro u hu
        have hcoe := congrFun hzero ⟨u, hu⟩
        dsimp at hcoe
        rw [← Finset.sum_coe_sort U (fun r => c_ext r * M r u)]
        convert hcoe using 1
        refine Finset.sum_congr rfl fun r _ => by simp [c_ext, r.2]
      have h2 := hInd c_ext h1 i.1 i.2
      simpa [c_ext, i.2] using h2
    simp only [hnot0, ↓reduceIte, mul_zero]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-! ## Section 2: `(n / 16, n / 16)`-Birigidity Density and Dense Nonzero-Product Pair Count -/

/-- An `n × n` `𝔽₂`-matrix `M` is `(g, h)`-row-rigid if every `U × V` submatrix with
`U.card ≤ g` and `n - h ≤ V.card` has linearly independent rows over `𝔽₂`. -/
def IsRowRigid {n : ℕ} (g h : ℕ) (M : Fin n → Fin n → ZMod 2) : Prop :=
  ∀ (U V : Finset (Fin n)), U.card ≤ g → n - h ≤ V.card →
    ∀ c : Fin n → ZMod 2, (∀ u ∈ V, ∑ i ∈ U, c i * M i u = 0) → ∀ i ∈ U, c i = 0

/-- Transpose-symmetric `(g, h)`-birigidity: both `M` and `Mᵀ` are `(g, h)`-row-rigid. -/
def IsBiRigid {n : ℕ} (g h : ℕ) (M : Fin n → Fin n → ZMod 2) : Prop :=
  IsRowRigid g h M ∧ IsRowRigid g h (fun i j => M j i)

lemma IsBiRigid.transpose {n g h : ℕ} {M : Fin n → Fin n → ZMod 2} (hM : IsBiRigid g h M) :
    IsBiRigid g h (fun i j => M j i) :=
  ⟨hM.2, hM.1⟩

lemma IsRowRigid.noZeroRow {n g h : ℕ} {M : Fin n → Fin n → ZMod 2}
    (hM : IsRowRigid g h M) (hg : 1 ≤ g) (_hh : h ≤ n) (i : Fin n) :
    ∃ k : Fin n, M i k ≠ 0 := by
  by_contra hall
  push Not at hall
  have h1 := hM {i} Finset.univ (by simp [hg]) (by simp) (fun _ => 1)
    (fun u _ => by simp [hall u]) i (Finset.mem_singleton_self i)
  exact one_ne_zero h1

private lemma choose_mul_seven_pow_le_eight_pow (n g : ℕ) (hg : g ≤ n) :
    n.choose g * 7 ^ (n - g) ≤ 8 ^ n := by
  have hbin : (1 + 7 : ℕ) ^ n = ∑ k ∈ Finset.range (n + 1), 1 ^ k * 7 ^ (n - k) * n.choose k :=
    add_pow 1 7 n
  have hmem : g ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun k => 1 ^ k * 7 ^ (n - k) * n.choose k)
    (fun _ _ => Nat.zero_le _) hmem
  rw [← hbin] at hle
  simpa [Nat.mul_comm] using hle

private lemma sixteen_choose_sq_four_pow_le_two_pow (n : ℕ) (hn : 32 ≤ n) :
    16 * (n.choose (n / 16)) ^ 2 * 4 ^ (n / 16) ≤ 2 ^ n := by
  set g := n / 16
  have hg_le : g ≤ n := Nat.div_le_self n 16
  have hg_ge2 : 2 ≤ g := by omega
  have h7 : n.choose g * 7 ^ (n - g) ≤ 8 ^ n := choose_mul_seven_pow_le_eight_pow n g hg_le
  have h7_sq : (n.choose g) ^ 2 * 49 ^ (n - g) ≤ 64 ^ n := by
    have hmul := Nat.mul_le_mul h7 h7
    calc
      (n.choose g) ^ 2 * 49 ^ (n - g)
        = (n.choose g * 7 ^ (n - g)) * (n.choose g * 7 ^ (n - g)) := by
            rw [sq, show (49 : ℕ) = 7 * 7 by norm_num, Nat.mul_pow]; ring
      _ ≤ 8 ^ n * 8 ^ n := hmul
      _ = 64 ^ n := by rw [← Nat.mul_pow]
  have hkey : 16 * 32 ^ n * 196 ^ g ≤ 49 ^ n := by
    let r := n % 16
    have hn_eq : n = 16 * g + r := (Nat.div_add_mod n 16).symm
    have hq : ∀ q : ℕ, 2 ≤ q → 16 * (32 ^ 16 * 196) ^ q ≤ (49 ^ 16) ^ q := by
      intro q hq
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
      induction d with
      | zero => norm_num
      | succ d ih =>
        have hstep : 32 ^ 16 * 196 ≤ 49 ^ 16 := by norm_num
        calc
          16 * (32 ^ 16 * 196) ^ (2 + (d + 1))
            = (16 * (32 ^ 16 * 196) ^ (2 + d)) * (32 ^ 16 * 196) := by
                rw [← Nat.add_assoc, pow_succ]; ring
          _ ≤ (49 ^ 16) ^ (2 + d) * 49 ^ 16 :=
              Nat.mul_le_mul (ih (by omega)) hstep
          _ = (49 ^ 16) ^ (2 + (d + 1)) := by rw [← Nat.add_assoc, ← pow_succ]
    rw [hn_eq, pow_add, pow_add, pow_mul, pow_mul]
    calc
      16 * ((32 ^ 16) ^ g * 32 ^ r) * 196 ^ g
        = (16 * (32 ^ 16 * 196) ^ g) * 32 ^ r := by rw [Nat.mul_pow]; ring
      _ ≤ (49 ^ 16) ^ g * 49 ^ r :=
          Nat.mul_le_mul (hq g hg_ge2) (Nat.pow_le_pow_left (by norm_num) r)
  have hpos49 : 0 < 49 ^ (n - g) := Nat.pos_of_ne_zero (by positivity)
  apply Nat.le_of_mul_le_mul_right _ hpos49
  calc
    16 * (n.choose g) ^ 2 * 4 ^ g * 49 ^ (n - g)
      = 16 * 4 ^ g * ((n.choose g) ^ 2 * 49 ^ (n - g)) := by ring
    _ ≤ 16 * 4 ^ g * 64 ^ n := Nat.mul_le_mul_left _ h7_sq
    _ = 2 ^ n * (16 * 32 ^ n * 4 ^ g) := by
        rw [show (64 : ℕ) = 2 * 32 by norm_num, Nat.mul_pow]; ring
    _ ≤ 2 ^ n * (49 ^ (n - g)) := by
        apply Nat.mul_le_mul_left
        apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero (by positivity : 49 ^ g ≠ 0))
        calc
          16 * 32 ^ n * 4 ^ g * 49 ^ g
            = 16 * 32 ^ n * 196 ^ g := by
                rw [show (196 : ℕ) = 4 * 49 by norm_num, Nat.mul_pow]; ring
          _ ≤ 49 ^ n := hkey
          _ = 49 ^ (n - g) * 49 ^ g := by rw [← pow_add, Nat.sub_add_cancel hg_le]

private lemma card_matrices_orthogonal_to_nonzero_vec {n : ℕ} (U V : Finset (Fin n))
    (c : U → ZMod 2) (hc : c ≠ 0) :
    (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 =>
      ∀ u ∈ V, (∑ i : U, c i * M i.1 u) = 0).card =
      2 ^ (n * n - V.card) := by
  have hex : ∃ i₀ : U, c i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hc (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hci₀ : c i₀ = 1 := (zmod2_eq_zero_or_one (c i₀)).resolve_left hi₀
  let FreeIdx := { p : Fin n × Fin n // ¬ (p.1 = i₀.1 ∧ p.2 ∈ V) }
  have hcard_free : Fintype.card FreeIdx = n * n - V.card := by
    let S_fix : Finset (Fin n × Fin n) := ({i₀.1} : Finset (Fin n)) ×ˢ V
    have hcard_fix : S_fix.card = V.card := by simp [S_fix]
    have hmem_fix : ∀ p : Fin n × Fin n, p ∈ S_fix ↔ (p.1 = i₀.1 ∧ p.2 ∈ V) := by
      rintro ⟨a, b⟩; simp [S_fix, eq_comm, and_comm]
    have heq : Fintype.card FreeIdx = (S_fixᶜ).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, Finset.mem_compl.mpr ((hmem_fix x.1).not.mpr x.2)⟩
          invFun := fun y => ⟨y.1, (hmem_fix y.1).not.mp (Finset.mem_compl.mp y.2)⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
    rw [heq, Finset.card_compl, Fintype.card_prod, Fintype.card_fin, hcard_fix]
  suffices hbij :
      (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 =>
        ∀ u ∈ V, (∑ i : U, c i * M i.1 u) = 0).card =
      Fintype.card (FreeIdx → ZMod 2) by
    rw [hbij, Fintype.card_fun, ZMod.card, hcard_free]
  rw [← Finset.card_univ]
  refine Finset.card_bij
    (fun (M : Fin n → Fin n → ZMod 2) _ (p : FreeIdx) => M p.1.1 p.1.2)
    (fun _ _ => Finset.mem_univ _)
    (fun M₁ hM₁ M₂ hM₂ hEq => ?_)
    (fun f _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM₁ hM₂
    ext r u
    by_cases h : r = i₀.1 ∧ u ∈ V
    · rcases h with ⟨rfl, huV⟩
      have hsum₁ := hM₁ u huV
      have hsum₂ := hM₂ u huV
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hci₀, one_mul] at hsum₁ hsum₂
      have herase_eq :
          (∑ i ∈ Finset.univ.erase i₀, c i * M₁ i.1 u) =
            ∑ i ∈ Finset.univ.erase i₀, c i * M₂ i.1 u := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i.1 ≠ i₀.1 := fun hval =>
          (Finset.ne_of_mem_erase hi) (Subtype.ext hval)
        have hp := congrFun hEq ⟨(i.1, u), fun h' => hne h'.1⟩
        dsimp at hp
        rw [hp]
      rw [herase_eq] at hsum₁
      exact add_right_cancel (hsum₁.trans hsum₂.symm)
    · exact congrFun hEq ⟨(r, u), h⟩
  · let M' : Fin n → Fin n → ZMod 2 := fun r u =>
      if h : r = i₀.1 ∧ u ∈ V then
        - ∑ i ∈ (Finset.univ.erase i₀).attach,
            c i.1 * f ⟨(i.1.1, u), fun h' =>
              (Finset.ne_of_mem_erase i.2) (Subtype.ext h'.1)⟩
      else f ⟨(r, u), h⟩
    refine ⟨M', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u huV
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hci₀, one_mul]
      have hi₀_val : M' i₀.1 u =
          - ∑ i ∈ (Finset.univ.erase i₀).attach,
              c i.1 * f ⟨(i.1.1, u), fun h' =>
                (Finset.ne_of_mem_erase i.2) (Subtype.ext h'.1)⟩ := by
        dsimp [M']
        simp [huV]
      have hsum_att :
          (∑ i ∈ Finset.univ.erase i₀, c i * M' i.1 u) =
            ∑ i ∈ (Finset.univ.erase i₀).attach, c i.1 * M' i.1.1 u :=
        (Finset.sum_attach (Finset.univ.erase i₀) (fun i => c i * M' i.1 u)).symm
      rw [hi₀_val, hsum_att]
      have hrest :
          (∑ i ∈ (Finset.univ.erase i₀).attach, c i.1 * M' i.1.1 u) =
            ∑ i ∈ (Finset.univ.erase i₀).attach,
              c i.1 * f ⟨(i.1.1, u), fun h' =>
                (Finset.ne_of_mem_erase i.2) (Subtype.ext h'.1)⟩ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : ¬ (i.1.1 = i₀.1 ∧ u ∈ V) := fun h' =>
          (Finset.ne_of_mem_erase i.2) (Subtype.ext h'.1)
        have hMi : M' i.1.1 u = f ⟨(i.1.1, u), hne⟩ := by
          dsimp only [M']; simp only [hne, ↓reduceDIte]
        rw [hMi]
      rw [hrest, neg_add_cancel]
    · ext ⟨⟨r, u⟩, hnot⟩
      dsimp [M']
      simp [hnot]

/-- For every `n ≥ 32` and `g = n / 16`, at most `1 / 16` of all `n × n` `𝔽₂`-matrices fail to be
`(g, g)`-row-rigid, and at most `1 / 8` fail to be `(g, g)`-birigid. -/
theorem card_not_rowRigid_le {n : ℕ} (hn : 32 ≤ n) :
    16 * (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 =>
      ¬ IsRowRigid (n / 16) (n / 16) M).card ≤ 2 ^ (n * n) := by
  set g := n / 16
  have hg_le : g ≤ n := Nat.div_le_self n 16
  let USet := (Finset.univ : Finset (Fin n)).powersetCard g
  let VSet := (Finset.univ : Finset (Fin n)).powersetCard (n - g)
  let BadUV (U V : Finset (Fin n)) : Finset (Fin n → Fin n → ZMod 2) :=
    ((Finset.univ : Finset (U → ZMod 2)).erase 0).biUnion fun c =>
      Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 =>
        ∀ u ∈ V, (∑ i : U, c i * M i.1 u) = 0
  have hsub :
      (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 => ¬ IsRowRigid g g M) ⊆
        USet.biUnion fun U => VSet.biUnion fun V => BadUV U V := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    unfold IsRowRigid at hM
    push Not at hM
    rcases hM with ⟨U₀, V₀, hU₀, hV₀, c₀, hvan₀, i₀, hi₀, hci₀⟩
    have hcompl_card : g - U₀.card ≤ (U₀ᶜ).card := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨Δ, hΔ_sub, hΔ_card⟩ := Finset.exists_subset_card_eq hcompl_card
    let U := U₀ ∪ Δ
    have hdisj : Disjoint U₀ Δ :=
      Finset.disjoint_left.mpr fun x hxU hxΔ => (Finset.mem_compl.mp (hΔ_sub hxΔ)) hxU
    have hU_card : U.card = g := by
      rw [Finset.card_union_of_disjoint hdisj, hΔ_card]; omega
    obtain ⟨V, hV_sub, hV_card⟩ := Finset.exists_subset_card_eq hV₀
    let c : U → ZMod 2 := fun i => if i.1 ∈ U₀ then c₀ i.1 else 0
    have hc_ne : c ≠ 0 := by
      intro h0
      have hiU : i₀ ∈ U := Finset.mem_union_left Δ hi₀
      have := congrFun h0 ⟨i₀, hiU⟩
      dsimp [c] at this
      simp only [hi₀, ↓reduceIte] at this
      exact hci₀ this
    refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU_card⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨V, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hV_card⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_erase.mpr ⟨hc_ne, Finset.mem_univ _⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro u huV
    have hsumU :
        (∑ i : U, c i * M i.1 u) = ∑ r ∈ U, (if r ∈ U₀ then c₀ r else 0) * M r u :=
      Finset.sum_coe_sort U (fun r => (if r ∈ U₀ then c₀ r else 0) * M r u)
    rw [hsumU, Finset.sum_union hdisj]
    have h1 : (∑ r ∈ U₀, (if r ∈ U₀ then c₀ r else 0) * M r u) = ∑ r ∈ U₀, c₀ r * M r u :=
      Finset.sum_congr rfl fun r hr => by simp [hr]
    have h2 : (∑ r ∈ Δ, (if r ∈ U₀ then c₀ r else 0) * M r u) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hrnot : r ∉ U₀ := Finset.mem_compl.mp (hΔ_sub hr)
        simp [hrnot]
    rw [h1, h2, add_zero]
    exact hvan₀ u (hV_sub huV)
  have hcard_badUV : ∀ U ∈ USet, ∀ V ∈ VSet,
      (BadUV U V).card ≤ 2 ^ g * 2 ^ (n * n - (n - g)) := by
    intro U hU V hV
    have hU_c : U.card = g := (Finset.mem_powersetCard.mp hU).2
    have hV_c : V.card = n - g := (Finset.mem_powersetCard.mp hV).2
    refine (Finset.card_biUnion_le).trans ?_
    calc
      (∑ c ∈ (Finset.univ : Finset (U → ZMod 2)).erase 0,
          (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 =>
            ∀ u ∈ V, (∑ i : U, c i * M i.1 u) = 0).card)
        ≤ ∑ _c ∈ (Finset.univ : Finset (U → ZMod 2)).erase 0, 2 ^ (n * n - (n - g)) := by
            refine Finset.sum_le_sum fun c hc => ?_
            rw [card_matrices_orthogonal_to_nonzero_vec U V c (Finset.ne_of_mem_erase hc), hV_c]
      _ ≤ ∑ _c ∈ (Finset.univ : Finset (U → ZMod 2)), 2 ^ (n * n - (n - g)) :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = 2 ^ g * 2 ^ (n * n - (n - g)) := by
          simp [ZMod.card, hU_c]
  have htotal :
      (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 => ¬ IsRowRigid g g M).card ≤
        n.choose g * n.choose g * (2 ^ g * 2 ^ (n * n - (n - g))) := by
    calc
      (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 => ¬ IsRowRigid g g M).card
        ≤ (USet.biUnion fun U => VSet.biUnion fun V => BadUV U V).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ U ∈ USet, (VSet.biUnion fun V => BadUV U V).card := Finset.card_biUnion_le
      _ ≤ ∑ U ∈ USet, ∑ V ∈ VSet, (BadUV U V).card :=
            Finset.sum_le_sum fun U _ => Finset.card_biUnion_le
      _ ≤ ∑ _U ∈ USet, ∑ _V ∈ VSet, (2 ^ g * 2 ^ (n * n - (n - g))) :=
            Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun V hV => hcard_badUV U hU V hV
      _ = USet.card * (VSet.card * (2 ^ g * 2 ^ (n * n - (n - g)))) := by simp
      _ = n.choose g * n.choose g * (2 ^ g * 2 ^ (n * n - (n - g))) := by
            have hUc : USet.card = n.choose g := by simp [USet]
            have hVc : VSet.card = n.choose g := by
              simp [VSet, Nat.choose_symm hg_le]
            rw [hUc, hVc, Nat.mul_assoc]
  have hn_le_n2 : n ≤ n * n := Nat.le_mul_self n
  have hexp : 2 ^ g * 2 ^ (n * n - (n - g)) = 4 ^ g * 2 ^ (n * n - n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  calc
    16 * (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 => ¬ IsRowRigid g g M).card
      ≤ 16 * (n.choose g * n.choose g * (2 ^ g * 2 ^ (n * n - (n - g)))) :=
          Nat.mul_le_mul_left 16 htotal
    _ = (16 * (n.choose g) ^ 2 * 4 ^ g) * 2 ^ (n * n - n) := by
          rw [hexp, sq]; ring
    _ ≤ 2 ^ n * 2 ^ (n * n - n) :=
          Nat.mul_le_mul_right _ (sixteen_choose_sq_four_pow_le_two_pow n hn)
    _ = 2 ^ (n * n) := by rw [← pow_add, Nat.add_sub_of_le hn_le_n2]

theorem card_not_biRigid_le {n : ℕ} (hn : 32 ≤ n) :
    8 * (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 =>
      ¬ IsBiRigid (n / 16) (n / 16) M).card ≤ 2 ^ (n * n) := by
  set g := n / 16
  let S₁ := Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 => ¬ IsRowRigid g g M
  let S₂ := Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 => ¬ IsRowRigid g g (fun i j => M j i)
  have hsub : (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 => ¬ IsBiRigid g g M) ⊆ S₁ ∪ S₂ := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsBiRigid, not_and_or] at hM
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hM
  have hS₂_eq : S₂.card = S₁.card := by
    refine Finset.card_bij
      (fun (M : Fin n → Fin n → ZMod 2) _ => fun i j => M j i)
      (fun M hM => by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hM
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact hM)
      (fun M₁ _ M₂ _ hEq => by
        ext i j; exact congrFun (congrFun hEq j) i)
      (fun M hM => ⟨fun i j => M j i, by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hM
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]; exact hM,
        by ext i j; rfl⟩)
  have hle : (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 => ¬ IsBiRigid g g M).card ≤
      2 * S₁.card := by
    calc
      (Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 => ¬ IsBiRigid g g M).card
        ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ = 2 * S₁.card := by rw [hS₂_eq]; ring
  have h16 := card_not_rowRigid_le hn
  dsimp only [S₁, g] at hle ⊢
  omega

/-- Number of nonzero output entries `(i, j)` of the `𝔽₂` matrix product `A * B`. -/
def f2ProdNonzeroCount {n : ℕ} (A B : Fin n → Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n => (∑ k : Fin n, A ij.1 k * B k ij.2) ≠ 0).card

/-- For any fixed `A : M_n(𝔽₂)` with no zero row (`n ≥ 1`), at least `1 / 3` of all `B ∈ M_n(𝔽₂)`
produce at least `⌈n² / 4⌉` (`n * n ≤ 4 * f2ProdNonzeroCount A B`) nonzero entries in `A * B`. -/
theorem card_dense_prod_of_noZeroRow {n : ℕ} (hn : 1 ≤ n)
    (A : Fin n → Fin n → ZMod 2) (hA : ∀ i : Fin n, ∃ k : Fin n, A i k ≠ 0) :
    2 ^ (n * n) ≤
      3 * (Finset.univ.filter fun B : Fin n → Fin n → ZMod 2 =>
        n * n ≤ 4 * f2ProdNonzeroCount A B).card := by
  have hmat_card : Fintype.card (Fin n → Fin n → ZMod 2) = 2 ^ (n * n) := by
    simp [ZMod.card, pow_mul]
  -- For each `(i, j)`, `∑ k, A i k * B k j = 0` holds for `2 ^ (n * n - 1)` matrices `B`.
  have hzero_ij : ∀ ij : Fin n × Fin n,
      2 * (Finset.univ.filter fun B : Fin n → Fin n → ZMod 2 =>
        (∑ k : Fin n, A ij.1 k * B k ij.2) = 0).card = 2 ^ (n * n) := by
    intro ⟨i, j⟩
    obtain ⟨k₀, hk₀⟩ := hA i
    let S_col := Finset.univ.filter fun b : Fin n → ZMod 2 => (∑ k : Fin n, A i k * b k) = 0
    have hS_col : 2 * S_col.card = 2 ^ n := by
      have hfib := card_linear_fiber_of_rowIndep {i} Finset.univ A (fun _ => 0) (fun _ => 0)
        (fun c' hvan i' hi' => by
          have hi_eq : i' = i := Finset.mem_singleton.mp hi'
          subst hi_eq
          have h0 := hvan k₀ (Finset.mem_univ k₀)
          simp only [Finset.sum_singleton] at h0
          exact (mul_eq_zero.mp h0).resolve_right hk₀)
      simpa [S_col] using hfib
    let Rest := { p : Fin n × Fin n // p.2 ≠ j }
    have hcard_rest : Fintype.card Rest = n * n - n := by
      let S_j : Finset (Fin n × Fin n) := Finset.univ ×ˢ ({j} : Finset (Fin n))
      have hmem_j : ∀ p : Fin n × Fin n, p ∈ S_j ↔ p.2 = j := by
        rintro ⟨a, b⟩; simp [S_j, eq_comm]
      have heq : Fintype.card Rest = (S_jᶜ).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x => ⟨x.1, Finset.mem_compl.mpr ((hmem_j x.1).not.mpr x.2)⟩
            invFun := fun y => ⟨y.1, (hmem_j y.1).not.mp (Finset.mem_compl.mp y.2)⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
      rw [heq, Finset.card_compl, Fintype.card_prod, Fintype.card_fin]
      simp [S_j]
    have hbij :
        (Finset.univ.filter fun B : Fin n → Fin n → ZMod 2 =>
          (∑ k : Fin n, A i k * B k j) = 0).card =
        S_col.card * Fintype.card (Rest → ZMod 2) := by
      rw [← Fintype.card_coe (S_col), ← Fintype.card_prod, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun B =>
            (⟨fun k => B.1 k j, by
              have hB := (Finset.mem_filter.mp B.2).2
              simpa [S_col] using hB⟩,
             fun p => B.1 p.1.1 p.1.2)
          invFun := fun bf =>
            ⟨fun k j' => if h : j' = j then bf.1.1 k else bf.2 ⟨(k, j'), h⟩, by
              have hbf := (Finset.mem_filter.mp bf.1.2).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte]
              exact hbf⟩
          left_inv := fun B => by
            ext k j'
            by_cases h : j' = j
            · subst h; simp
            · simp [h]
          right_inv := fun bf => by
            ext k
            · simp
            · simp [k.2] }
    rw [hbij, Fintype.card_fun, ZMod.card, hcard_rest]
    calc
      2 * (S_col.card * 2 ^ (n * n - n))
        = (2 * S_col.card) * 2 ^ (n * n - n) := by ring
      _ = 2 ^ n * 2 ^ (n * n - n) := by rw [hS_col]
      _ = 2 ^ (n * n) := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_mul_self n)]
  let zeroCount (B : Fin n → Fin n → ZMod 2) : ℕ :=
    (Finset.univ.filter fun ij : Fin n × Fin n => (∑ k : Fin n, A ij.1 k * B k ij.2) = 0).card
  have hcompl_z : ∀ B, zeroCount B + f2ProdNonzeroCount A B = n * n := fun B => by
    have h := card_filter_add_not
      (Finset.univ : Finset (Fin n × Fin n))
      (fun ij : Fin n × Fin n => (∑ k : Fin n, A ij.1 k * B k ij.2) = 0)
    simpa [zeroCount, f2ProdNonzeroCount] using h
  have hsum_zero :
      2 * (∑ B : Fin n → Fin n → ZMod 2, zeroCount B) = (n * n) * 2 ^ (n * n) := by
    have hswap :
        (∑ B : Fin n → Fin n → ZMod 2, zeroCount B) =
          ∑ ij : Fin n × Fin n,
            (Finset.univ.filter fun B : Fin n → Fin n → ZMod 2 =>
              (∑ k : Fin n, A ij.1 k * B k ij.2) = 0).card := by
      simp only [zeroCount, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    simp_rw [hzero_ij]
    simp [Fintype.card_prod]
  let B_dense := Finset.univ.filter fun B : Fin n → Fin n → ZMod 2 =>
    n * n ≤ 4 * f2ProdNonzeroCount A B
  let B_sparse := Finset.univ.filter fun B : Fin n → Fin n → ZMod 2 =>
    ¬ (n * n ≤ 4 * f2ProdNonzeroCount A B)
  have hpart : B_dense.card + B_sparse.card = 2 ^ (n * n) := by
    have h := card_filter_add_not
      (Finset.univ : Finset (Fin n → Fin n → ZMod 2))
      (fun B => n * n ≤ 4 * f2ProdNonzeroCount A B)
    simpa [B_dense, B_sparse, hmat_card] using h
  have hsparse_sum :
      (3 * (n * n) + 1) * B_sparse.card ≤ 4 * ∑ B ∈ B_sparse, zeroCount B := by
    have hpt : ∀ B ∈ B_sparse, 3 * (n * n) + 1 ≤ 4 * zeroCount B := fun B hB => by
      simp only [B_sparse, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      have hc := hcompl_z B
      omega
    calc
      (3 * (n * n) + 1) * B_sparse.card
        = ∑ _B ∈ B_sparse, (3 * (n * n) + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ B ∈ B_sparse, 4 * zeroCount B := Finset.sum_le_sum hpt
      _ = 4 * ∑ B ∈ B_sparse, zeroCount B := by rw [Finset.mul_sum]
  have hsum_le : ∑ B ∈ B_sparse, zeroCount B ≤ ∑ B : Fin n → Fin n → ZMod 2, zeroCount B :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hn2_pos : 1 ≤ n * n := Nat.mul_pos hn hn
  have hsparse_bound : 3 * B_sparse.card ≤ 2 * 2 ^ (n * n) := by
    have h1 : 3 * (n * n) * B_sparse.card ≤ 2 * (n * n) * 2 ^ (n * n) := by
      calc
        3 * (n * n) * B_sparse.card
          ≤ (3 * (n * n) + 1) * B_sparse.card := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 4 * ∑ B ∈ B_sparse, zeroCount B := hsparse_sum
        _ ≤ 4 * ∑ B : Fin n → Fin n → ZMod 2, zeroCount B := Nat.mul_le_mul_left 4 hsum_le
        _ = 2 * (2 * ∑ B : Fin n → Fin n → ZMod 2, zeroCount B) := by ring
        _ = 2 * ((n * n) * 2 ^ (n * n)) := by rw [hsum_zero]
        _ = 2 * (n * n) * 2 ^ (n * n) := by ring
    have h2 : (n * n) * (3 * B_sparse.card) ≤ (n * n) * (2 * 2 ^ (n * n)) := by
      linarith
    exact Nat.le_of_mul_le_mul_left h2 hn2_pos
  dsimp only [B_dense] at hpart
  omega

/-- Set of `(n / 16, n / 16)`-birigid matrix pairs `(A, B) ∈ M_n(𝔽₂)²` whose product `A * B` has
at least `⌈n² / 4⌉` nonzero entries. -/
noncomputable def goodRigidPairs (n : ℕ) :
    Finset ((Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2)) :=
  Finset.univ.filter fun p =>
    IsBiRigid (n / 16) (n / 16) p.1 ∧ IsBiRigid (n / 16) (n / 16) p.2 ∧
      n * n ≤ 4 * f2ProdNonzeroCount p.1 p.2

/-- For every `n ≥ 32`, strictly more than `1 / 6` of all `2 ^ (2 n²)` pairs in `M_n(𝔽₂)²` belong
to `goodRigidPairs n`. -/
theorem two_pow_lt_six_mul_goodRigidPairs {n : ℕ} (hn : 32 ≤ n) :
    2 ^ (2 * (n * n)) < 6 * (goodRigidPairs n).card := by
  set g := n / 16
  have hmat_card : Fintype.card (Fin n → Fin n → ZMod 2) = 2 ^ (n * n) := by
    simp [ZMod.card, pow_mul]
  let RigidSet := Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 => IsBiRigid g g M
  let NonRigidSet := Finset.univ.filter fun M : Fin n → Fin n → ZMod 2 => ¬ IsBiRigid g g M
  have hpartR : RigidSet.card + NonRigidSet.card = 2 ^ (n * n) := by
    have h := card_filter_add_not
      (Finset.univ : Finset (Fin n → Fin n → ZMod 2))
      (fun M => IsBiRigid g g M)
    simpa [RigidSet, NonRigidSet, hmat_card] using h
  have hnonR : 8 * NonRigidSet.card ≤ 2 ^ (n * n) := card_not_biRigid_le hn
  have hR_ge : 7 * 2 ^ (n * n) ≤ 8 * RigidSet.card := by omega
  -- For each `A ∈ RigidSet`, at least `5 / 24` of `B` lie in `RigidSet ∩ Dense(A)`.
  let GoodB (A : Fin n → Fin n → ZMod 2) :=
    Finset.univ.filter fun B : Fin n → Fin n → ZMod 2 =>
      IsBiRigid g g B ∧ n * n ≤ 4 * f2ProdNonzeroCount A B
  have hGoodB_ge : ∀ A ∈ RigidSet, 5 * 2 ^ (n * n) ≤ 24 * (GoodB A).card := by
    intro A hA
    have hA_rig : IsBiRigid g g A := (Finset.mem_filter.mp hA).2
    have hnoZero : ∀ i : Fin n, ∃ k : Fin n, A i k ≠ 0 :=
      hA_rig.1.noZeroRow (by omega) (Nat.div_le_self n 16)
    have hdense := card_dense_prod_of_noZeroRow (by omega) A hnoZero
    let DenseA := Finset.univ.filter fun B : Fin n → Fin n → ZMod 2 =>
      n * n ≤ 4 * f2ProdNonzeroCount A B
    have hsub : DenseA ⊆ GoodB A ∪ NonRigidSet := by
      intro B hB
      simp only [DenseA, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      by_cases hBr : IsBiRigid g g B
      · exact Finset.mem_union_left _ (by simp [GoodB, hBr, hB])
      · exact Finset.mem_union_right _ (by simp [NonRigidSet, hBr])
    have hle : DenseA.card ≤ (GoodB A).card + NonRigidSet.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    dsimp only [DenseA] at hle
    omega
  have hfib_eq :
      (goodRigidPairs n).card = ∑ A ∈ RigidSet, (GoodB A).card := by
    have heq : goodRigidPairs n = (RigidSet.sigma GoodB).map
        ⟨fun x => (x.1, x.2), fun x y h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          cases x; cases y; dsimp at h1 h2; subst h1 h2; rfl⟩ := by
      ext ⟨A, B⟩
      simp only [goodRigidPairs, RigidSet, GoodB, g, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_map, Finset.mem_sigma, Sigma.exists]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨A, B, ⟨h1, h2, h3⟩, rfl⟩
      · rintro ⟨A', B', ⟨h1, h2, h3⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨h1, h2, h3⟩
    rw [heq, Finset.card_map, Finset.card_sigma]
  have h192 : 35 * 2 ^ (2 * (n * n)) ≤ 192 * (goodRigidPairs n).card := by
    calc
      35 * 2 ^ (2 * (n * n))
        = (7 * 2 ^ (n * n)) * (5 * 2 ^ (n * n)) := by
            rw [two_mul, pow_add]; ring
      _ ≤ (8 * RigidSet.card) * (5 * 2 ^ (n * n)) :=
          Nat.mul_le_mul_right _ hR_ge
      _ = 8 * ∑ _A ∈ RigidSet, (5 * 2 ^ (n * n)) := by
          simp [Nat.mul_assoc]
      _ ≤ 8 * ∑ A ∈ RigidSet, (24 * (GoodB A).card) :=
          Nat.mul_le_mul_left 8 (Finset.sum_le_sum hGoodB_ge)
      _ = 192 * ∑ A ∈ RigidSet, (GoodB A).card := by
          rw [← Finset.mul_sum]; ring
      _ = 192 * (goodRigidPairs n).card := by rw [hfib_eq]
  have hpos : 0 < 2 ^ (2 * (n * n)) := Nat.pos_of_ne_zero (by positivity)
  omega


/-! ## Section 3: Multi-Column Cylinder Rigidity and Adaptive Input Query Trees -/

private lemma card_sub_le_twentyfour_mul_min_div16 {n : ℕ} (hn : 32 ≤ n)
    (U : Finset (Fin n)) :
    U.card ≤ 24 * min (n / 16) U.card := by
  by_cases hle : U.card ≤ n / 16
  · rw [Nat.min_eq_right hle]; omega
  · rw [Nat.min_eq_left (by omega)]
    have hU_le : U.card ≤ n := (Finset.card_le_univ U).trans (by simp)
    omega

/-- One-sided light-column agreement bound: if every output coordinate `(i, j) ∈ OutSub` lies in a
`QB`-light column (`(QB.filter (fun p => p.2 = j)).card ≤ n / 16`) and `24 * r ≤ OutSub.card`, then
at most a `2 ^ (-r)` fraction of pairs `(A, B)` in the `(QA, QB)`-cylinder have `A` `(n/16, n/16)`-
row-rigid and satisfy `∀ ij ∈ OutSub, (A * B)_{ij} = outVal ij`. -/
private theorem oneSide_lightCol_agree_le {n : ℕ} (hn : 32 ≤ n)
    (QA QB OutSub : Finset (Fin n × Fin n))
    (a₀ b₀ outVal : Fin n × Fin n → ZMod 2) (r : ℕ)
    (hLight : ∀ ij ∈ OutSub, (QB.filter fun p => p.2 = ij.2).card ≤ n / 16)
    (hOutCard : 24 * r ≤ OutSub.card) :
    2 ^ r *
      (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
        IsRowRigid (n / 16) (n / 16) p.1 ∧
        (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧
        (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q) ∧
        ∀ ij ∈ OutSub, (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = outVal ij).card ≤
      (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
        (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧ (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q)).card := by
  set g := n / 16
  let CylA := Finset.univ.filter fun A : Fin n → Fin n → ZMod 2 =>
    ∀ q ∈ QA, A q.1 q.2 = a₀ q
  let CylB := Finset.univ.filter fun B : Fin n → Fin n → ZMod 2 =>
    ∀ q ∈ QB, B q.1 q.2 = b₀ q
  let V (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun u => (u, j) ∉ QB
  let UFull (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => (i, j) ∈ OutSub
  have hCylB_card : CylB.card = ∏ j : Fin n, 2 ^ (V j).card := by
    let ColCyl (j : Fin n) : Finset (Fin n → ZMod 2) :=
      Finset.univ.filter fun b => ∀ u ∉ V j, b u = b₀ (u, j)
    have hcol_card : ∀ j : Fin n, (ColCyl j).card = 2 ^ (V j).card := fun j => by
      have h := card_linear_fiber_of_rowIndep ∅ (V j) (fun _ _ => 0)
        (fun u => b₀ (u, j)) (fun _ => 0) (fun _ _ _ hi => (Finset.notMem_empty _ hi).elim)
      simpa [ColCyl] using h
    have hbij : CylB.card = (Fintype.piFinset ColCyl).card := by
      refine Finset.card_bij
        (fun (B : Fin n → Fin n → ZMod 2) _ (j : Fin n) (u : Fin n) => B u j)
        (fun B hB => by
          simp only [CylB, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          simp only [Fintype.mem_piFinset, ColCyl, Finset.mem_filter, Finset.mem_univ,
            true_and, V, not_not]
          intro j u hu
          exact hB (u, j) hu)
        (fun B₁ _ B₂ _ hEq => by ext u j; exact congrFun (congrFun hEq j) u)
        (fun f hf => ⟨fun u j => f j u, by
          simp only [Fintype.mem_piFinset, ColCyl, Finset.mem_filter, Finset.mem_univ,
            true_and, V, not_not] at hf
          simp only [CylB, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨u, j⟩ hq
          exact hf j u hq, by ext j u; rfl⟩)
    rw [hbij, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun j _ => hcol_card j
  -- For each rigid `A ∈ CylA`, bound the fiber of agreeing `B ∈ CylB`.
  let GoodB (A : Fin n → Fin n → ZMod 2) :=
    CylB.filter fun B => ∀ ij ∈ OutSub, (∑ u : Fin n, A ij.1 u * B u ij.2) = outVal ij
  have hGoodB_le : ∀ A ∈ CylA, IsRowRigid g g A → 2 ^ r * (GoodB A).card ≤ CylB.card := by
    intro A _ hArig
    have hU_sub : ∀ j : Fin n, ∃ Uj : Finset (Fin n),
        Uj ⊆ UFull j ∧ Uj.card = min g (UFull j).card :=
      fun j => Finset.exists_subset_card_eq (Nat.min_le_right g (UFull j).card)
    choose Uj hUj_sub hUj_card using hU_sub
    let GoodCol (j : Fin n) : Finset (Fin n → ZMod 2) :=
      Finset.univ.filter fun b =>
        (∀ u ∉ V j, b u = b₀ (u, j)) ∧
        ∀ i ∈ Uj j, (∑ u : Fin n, A i u * b u) = outVal (i, j)
    have hGoodCol_card : ∀ j : Fin n,
        2 ^ (Uj j).card * (GoodCol j).card = 2 ^ (V j).card := fun j => by
      refine card_linear_fiber_of_rowIndep (Uj j) (V j) A
        (fun u => b₀ (u, j)) (fun i => outVal (i, j)) ?_
      by_cases hne : (Uj j).Nonempty
      · rcases hne with ⟨i₀, hi₀⟩
        have hmem_out : (i₀, j) ∈ OutSub := by
          have := hUj_sub j hi₀
          simpa [UFull] using this
        have hlight_j : (QB.filter fun p => p.2 = j).card ≤ g := hLight (i₀, j) hmem_out
        have hVj_compl : ((V j)ᶜ).card = (QB.filter fun p => p.2 = j).card := by
          refine Finset.card_bij
            (fun (u : Fin n) _ => (u, j))
            (fun u hu => by
              have hu' : (u, j) ∈ QB := by simpa [V] using hu
              exact Finset.mem_filter.mpr ⟨hu', rfl⟩)
            (fun u₁ _ u₂ _ h => (Prod.mk.inj h).1)
            (fun p hp => by
              rcases Finset.mem_filter.mp hp with ⟨hpQ, hp2⟩
              refine ⟨p.1, ?_, Prod.ext rfl hp2.symm⟩
              have hp_eq : (p.1, j) = p := Prod.ext rfl hp2.symm
              have : (p.1, j) ∈ QB := by rw [hp_eq]; exact hpQ
              simpa [V] using this)
        have hVj_ge : n - g ≤ (V j).card := by
          have hc := Finset.card_add_card_compl (V j)
          rw [Fintype.card_fin, hVj_compl] at hc
          omega
        exact hArig (Uj j) (V j) (by rw [hUj_card]; exact Nat.min_le_left _ _) hVj_ge
      · intro _ _ i hi
        exact False.elim (hne ⟨i, hi⟩)
    have hinj_pi : (GoodB A).card ≤ (Fintype.piFinset GoodCol).card := by
      refine Finset.card_le_card_of_injOn
        (fun (B : Fin n → Fin n → ZMod 2) (j : Fin n) (u : Fin n) => B u j)
        (fun B hB => by
          rw [Finset.mem_coe] at hB ⊢
          rcases Finset.mem_filter.mp hB with ⟨hBCyl, hBOut⟩
          simp only [CylB, Finset.mem_filter, Finset.mem_univ, true_and] at hBCyl
          simp only [Fintype.mem_piFinset, GoodCol, Finset.mem_filter, Finset.mem_univ,
            true_and, V, not_not]
          intro j
          refine ⟨fun u hu => hBCyl (u, j) hu, fun i hi => ?_⟩
          have hi_out : (i, j) ∈ OutSub := by
            have := hUj_sub j hi
            simpa [UFull] using this
          exact hBOut (i, j) hi_out)
        (fun B₁ _ B₂ _ hEq => by ext u j; exact congrFun (congrFun hEq j) u)
    have hr_le_sum : r ≤ ∑ j : Fin n, (Uj j).card := by
      have hOut_eq : OutSub.card = ∑ j : Fin n, (UFull j).card := by
        have h1 : OutSub.card = ∑ j : Fin n, (OutSub.filter fun p => p.2 = j).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext ⟨i, j⟩; simp
          · intro j₁ _ j₂ _ hne s hs₁ hs₂ x hx
            have h1' := (Finset.mem_filter.mp (hs₁ hx)).2
            have h2' := (Finset.mem_filter.mp (hs₂ hx)).2
            exact (hne (h1'.symm.trans h2')).elim
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.card_bij
          (fun p _ => p.1)
          (fun p hp => by
            rcases Finset.mem_filter.mp hp with ⟨hpO, rfl⟩
            simpa [UFull] using hpO)
          (fun p₁ hp₁ p₂ hp₂ h => by
            have h1' := (Finset.mem_filter.mp hp₁).2
            have h2' := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext h (h1'.trans h2'.symm))
          (fun i hi => ⟨(i, j), Finset.mem_filter.mpr ⟨by simpa [UFull] using hi, rfl⟩, rfl⟩)
      have h24 : 24 * r ≤ 24 * ∑ j : Fin n, (Uj j).card := by
        calc
          24 * r ≤ OutSub.card := hOutCard
          _ = ∑ j : Fin n, (UFull j).card := hOut_eq
          _ ≤ ∑ j : Fin n, 24 * min g (UFull j).card :=
              Finset.sum_le_sum fun j _ => card_sub_le_twentyfour_mul_min_div16 hn (UFull j)
          _ = 24 * ∑ j : Fin n, (Uj j).card := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [hUj_card]
      omega
    calc
      2 ^ r * (GoodB A).card
        ≤ 2 ^ (∑ j : Fin n, (Uj j).card) * (Fintype.piFinset GoodCol).card :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hr_le_sum) hinj_pi
      _ = (∏ j : Fin n, 2 ^ (Uj j).card) * (∏ j : Fin n, (GoodCol j).card) := by
          rw [Finset.prod_pow_eq_pow_sum, Fintype.card_piFinset]
      _ = ∏ j : Fin n, (2 ^ (Uj j).card * (GoodCol j).card) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ j : Fin n, 2 ^ (V j).card :=
          Finset.prod_congr rfl fun j _ => hGoodCol_card j
      _ = CylB.card := hCylB_card.symm
  -- Sum over all `A ∈ CylA`.
  let Target := Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
    IsRowRigid g g p.1 ∧
    (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧
    (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q) ∧
    ∀ ij ∈ OutSub, (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = outVal ij
  let CylARig := CylA.filter fun A => IsRowRigid g g A
  have hTarget_eq : Target.card = ∑ A ∈ CylARig, (GoodB A).card := by
    have heq : Target = (CylARig.sigma GoodB).map
        ⟨fun x => (x.1, x.2), fun x y h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          cases x; cases y; dsimp at h1 h2; subst h1 h2; rfl⟩ := by
      ext ⟨A, B⟩
      simp only [Target, CylARig, CylA, GoodB, CylB, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_map, Finset.mem_sigma, Sigma.exists]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨A, B, ⟨⟨h2, h1⟩, h3, h4⟩, rfl⟩
      · rintro ⟨A', B', ⟨⟨h2, h1⟩, h3, h4⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨h1, h2, h3, h4⟩
    rw [heq, Finset.card_map, Finset.card_sigma]
  have hCyl_eq :
      (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
        (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧ (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q)).card =
      CylA.card * CylB.card := by
    rw [← Finset.card_product]
    congr 1
    ext ⟨A, B⟩
    simp [CylA, CylB]
  rw [hCyl_eq]
  calc
    2 ^ r * Target.card
      = ∑ A ∈ CylARig, 2 ^ r * (GoodB A).card := by rw [hTarget_eq, Finset.mul_sum]
    _ ≤ ∑ _A ∈ CylARig, CylB.card :=
        Finset.sum_le_sum fun A hA =>
          hGoodB_le A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2
    _ ≤ ∑ _A ∈ CylA, CylB.card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = CylA.card * CylB.card := by simp
/-- **Multi-Column Cylinder Birigidity Agreement Bound**:
For every `n ≥ 32` (`g = n / 16`), `k ≥ 96 * r`, query cylinder `(QA, QB)` with
`QA.card + QB.card ≤ (g + 1) * Nat.sqrt (k / 2)`, and output set `OutW` with `k ≤ OutW.card`, at
most a `2 ^ (-r)` fraction of matrix pairs `(A, B)` in the `(QA, QB)`-cylinder are `(g, g)`-birigid
and agree with `outVal` on `OutW`. -/
theorem cylinder_biRigid_agree_le {n : ℕ} (hn : 32 ≤ n)
    (QA QB OutW : Finset (Fin n × Fin n))
    (a₀ b₀ outVal : Fin n × Fin n → ZMod 2) (r k : ℕ)
    (hk : 96 * r ≤ k) (hOutW : k ≤ OutW.card)
    (hQuery : QA.card + QB.card ≤ (n / 16 + 1) * Nat.sqrt (k / 2)) :
    2 ^ r *
      (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
        IsBiRigid (n / 16) (n / 16) p.1 ∧
        IsBiRigid (n / 16) (n / 16) p.2 ∧
        (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧
        (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q) ∧
        ∀ ij ∈ OutW, (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = outVal ij).card ≤
      (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
        (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧ (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q)).card := by
  set g := n / 16
  set s := Nat.sqrt (k / 2)
  let H_A : Finset (Fin n) :=
    Finset.univ.filter fun i => g + 1 ≤ (QA.filter fun p => p.1 = i).card
  let H_B : Finset (Fin n) :=
    Finset.univ.filter fun j => g + 1 ≤ (QB.filter fun p => p.2 = j).card
  have hHA_mul : (g + 1) * H_A.card ≤ QA.card := by
    calc
      (g + 1) * H_A.card
        = ∑ _i ∈ H_A, (g + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ H_A, (QA.filter fun p => p.1 = i).card :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ = (H_A.biUnion fun i => QA.filter fun p => p.1 = i).card := by
          rw [Finset.card_biUnion]
          intro i₁ _ i₂ _ hne t ht₁ ht₂ x hx
          have h1 := (Finset.mem_filter.mp (ht₁ hx)).2
          have h2 := (Finset.mem_filter.mp (ht₂ hx)).2
          exact (hne (h1.symm.trans h2)).elim
      _ ≤ QA.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
          Finset.filter_subset _ _)
  have hHB_mul : (g + 1) * H_B.card ≤ QB.card := by
    calc
      (g + 1) * H_B.card
        = ∑ _j ∈ H_B, (g + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ H_B, (QB.filter fun p => p.2 = j).card :=
          Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
      _ = (H_B.biUnion fun j => QB.filter fun p => p.2 = j).card := by
          rw [Finset.card_biUnion]
          intro j₁ _ j₂ _ hne t ht₁ ht₂ x hx
          have h1 := (Finset.mem_filter.mp (ht₁ hx)).2
          have h2 := (Finset.mem_filter.mp (ht₂ hx)).2
          exact (hne (h1.symm.trans h2)).elim
      _ ≤ QB.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
          Finset.filter_subset _ _)
  have hsum_H : H_A.card + H_B.card ≤ s := by
    have hmul : (g + 1) * (H_A.card + H_B.card) ≤ (g + 1) * s := by
      calc
        (g + 1) * (H_A.card + H_B.card) = (g + 1) * H_A.card + (g + 1) * H_B.card := by ring
        _ ≤ QA.card + QB.card := Nat.add_le_add hHA_mul hHB_mul
        _ ≤ (g + 1) * s := hQuery
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos g)
  have hprod_H : 4 * (H_A.card * H_B.card) ≤ k / 2 := by
    have hamgm : 4 * (H_A.card * H_B.card) ≤ (H_A.card + H_B.card) * (H_A.card + H_B.card) := by
      have hZ : (4 * (H_A.card * H_B.card : ℤ)) ≤
          (H_A.card + H_B.card : ℤ) * (H_A.card + H_B.card : ℤ) := by
        have hsq_nn : 0 ≤ ((H_A.card : ℤ) - (H_B.card : ℤ)) ^ 2 := sq_nonneg _
        linarith
      exact_mod_cast hZ
    have hsq : (H_A.card + H_B.card) * (H_A.card + H_B.card) ≤ s * s :=
      Nat.mul_le_mul hsum_H hsum_H
    exact hamgm.trans (hsq.trans (Nat.sqrt_le (k / 2)))
  let Out_lightB := OutW.filter fun p => p.2 ∉ H_B
  let Out_heavyB := OutW.filter fun p => p.2 ∈ H_B
  let Out_lightA := OutW.filter fun p => p.1 ∉ H_A
  have hpartB : Out_lightB.card + Out_heavyB.card = OutW.card := by
    have h := card_filter_add_not OutW (fun p => p.2 ∈ H_B)
    simpa [Out_lightB, Out_heavyB, add_comm] using h
  have hheavy_sub : Out_heavyB ⊆ Out_lightA ∪ H_A ×ˢ H_B := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpO, hpB⟩
    by_cases hpA : p.1 ∈ H_A
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hpA, hpB⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpO, hpA⟩)
  have hheavy_le : Out_heavyB.card ≤ Out_lightA.card + H_A.card * H_B.card := by
    calc
      Out_heavyB.card ≤ (Out_lightA ∪ H_A ×ˢ H_B).card := Finset.card_le_card hheavy_sub
      _ ≤ Out_lightA.card + (H_A ×ˢ H_B).card := Finset.card_union_le _ _
      _ = Out_lightA.card + H_A.card * H_B.card := by rw [Finset.card_product]
  have hsplit_24 : 24 * r ≤ Out_lightB.card ∨ 24 * r ≤ Out_lightA.card := by omega
  rcases hsplit_24 with hLB | hLA
  · have hsub :
        (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
          IsBiRigid g g p.1 ∧ IsBiRigid g g p.2 ∧
          (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧ (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q) ∧
          ∀ ij ∈ OutW, (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = outVal ij) ⊆
        (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
          IsRowRigid g g p.1 ∧
          (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧ (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q) ∧
          ∀ ij ∈ Out_lightB, (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = outVal ij) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.1, hp.2.2.1, hp.2.2.2.1, fun ij hij => hp.2.2.2.2 ij (Finset.mem_filter.mp hij).1⟩
    refine (Nat.mul_le_mul_left (2 ^ r) (Finset.card_le_card hsub)).trans ?_
    refine oneSide_lightCol_agree_le hn QA QB Out_lightB a₀ b₀ outVal r (fun ij hij => ?_) hLB
    have hnot : ij.2 ∉ H_B := (Finset.mem_filter.mp hij).2
    simp only [H_B, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    omega
  · -- Transpose `(A, B) ↦ (Bᵀ, Aᵀ)` reduces `Out_lightA` directly to `oneSide_lightCol_agree_le`.
    let swapEmb : (Fin n × Fin n) ↪ (Fin n × Fin n) :=
      ⟨Prod.swap, Prod.swap_injective⟩
    let QA' := QB.map swapEmb
    let QB' := QA.map swapEmb
    let Out' := Out_lightA.map swapEmb
    let a₀' : Fin n × Fin n → ZMod 2 := fun p => b₀ p.swap
    let b₀' : Fin n × Fin n → ZMod 2 := fun p => a₀ p.swap
    let outVal' : Fin n × Fin n → ZMod 2 := fun p => outVal p.swap
    have hLight' : ∀ ij ∈ Out', (QB'.filter fun p => p.2 = ij.2).card ≤ g := by
      intro ij hij
      rcases Finset.mem_map.mp hij with ⟨pq, hpq, rfl⟩
      have hnot : pq.1 ∉ H_A := (Finset.mem_filter.mp hpq).2
      simp only [H_A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hcard_eq : (QB'.filter fun p => p.2 = pq.1).card =
          (QA.filter fun p => p.1 = pq.1).card := by
        refine Finset.card_bij
          (fun p _ => p.swap)
          (fun p hp => by
            rcases Finset.mem_filter.mp hp with ⟨hpQ, hp2⟩
            rcases Finset.mem_map.mp hpQ with ⟨q, hq, rfl⟩
            exact Finset.mem_filter.mpr ⟨hq, hp2⟩)
          (fun x _ y _ h => by cases x; cases y; cases h; rfl)
          (fun q hq => by
            rcases Finset.mem_filter.mp hq with ⟨hqQ, hq1⟩
            exact ⟨q.swap, Finset.mem_filter.mpr
              ⟨Finset.mem_map.mpr ⟨q, hqQ, rfl⟩, hq1⟩, by cases q; rfl⟩)
      change (QB'.filter fun p => p.2 = pq.1).card ≤ g
      rw [hcard_eq]
      omega
    have hOutCard' : 24 * r ≤ Out'.card := by simpa [Out'] using hLA
    have hone := oneSide_lightCol_agree_le hn QA' QB' Out' a₀' b₀' outVal' r hLight' hOutCard'
    have hCyl_bij :
        (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
          (∀ q ∈ QA', p.1 q.1 q.2 = a₀' q) ∧ (∀ q ∈ QB', p.2 q.1 q.2 = b₀' q)).card =
        (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
          (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧ (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q)).card := by
      refine Finset.card_bij
        (fun p _ => (fun i j => p.2 j i, fun i j => p.1 j i))
        (fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨fun q hq => ?_, fun q hq => ?_⟩
          · exact hp.2 q.swap (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
          · exact hp.1 q.swap (Finset.mem_map.mpr ⟨q, hq, rfl⟩))
        (fun p₁ _ p₂ _ h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          ext i j
          · exact congrFun (congrFun h2 j) i
          · exact congrFun (congrFun h1 j) i)
        (fun p hp => ⟨(fun i j => p.2 j i, fun i j => p.1 j i), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨fun q hq => ?_, fun q hq => ?_⟩
          · rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
            exact hp.2 q₀ hq₀
          · rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
            exact hp.1 q₀ hq₀,
          by ext i j <;> rfl⟩)
    have hGood_le :
        (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
          IsBiRigid g g p.1 ∧ IsBiRigid g g p.2 ∧
          (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧ (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q) ∧
          ∀ ij ∈ OutW, (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = outVal ij).card ≤
        (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
          IsRowRigid g g p.1 ∧
          (∀ q ∈ QA', p.1 q.1 q.2 = a₀' q) ∧ (∀ q ∈ QB', p.2 q.1 q.2 = b₀' q) ∧
          ∀ ij ∈ Out', (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = outVal' ij).card := by
      refine Finset.card_le_card_of_injOn
        (fun p => (fun i j => p.2 j i, fun i j => p.1 j i))
        (fun p hp => by
          rw [Finset.mem_coe] at hp ⊢
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨hp.2.1.2, fun q hq => ?_, fun q hq => ?_, fun ij hij => ?_⟩
          · rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
            exact hp.2.2.2.1 q₀ hq₀
          · rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
            exact hp.2.2.1 q₀ hq₀
          · rcases Finset.mem_map.mp hij with ⟨pq, hpq, rfl⟩
            have h1 := hp.2.2.2.2 pq (Finset.mem_filter.mp hpq).1
            change (∑ u : Fin n, p.2 u pq.2 * p.1 pq.1 u) = outVal pq.swap.swap
            rw [Prod.swap_swap, ← h1]
            refine Finset.sum_congr rfl fun u _ => mul_comm _ _)
        (fun p₁ _ p₂ _ h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          ext i j
          · exact congrFun (congrFun h2 j) i
          · exact congrFun (congrFun h1 j) i)
    rw [← hCyl_bij]
    exact (Nat.mul_le_mul_left (2 ^ r) hGood_le).trans hone

/-- Adaptive binary decision tree querying entries of `(A, B) ∈ M_n(𝔽₂)²` and returning a leaf
subset of written output coordinates together with their predicted `𝔽₂` parities. -/
inductive InputTree (n : ℕ) : Type
  | leaf (outSet : Finset (Fin n × Fin n)) (outVal : Fin n × Fin n → ZMod 2)
  | queryA (pq : Fin n × Fin n) (b0 b1 : InputTree n)
  | queryB (pq : Fin n × Fin n) (b0 b1 : InputTree n)

/-- Worst-case query depth of an `InputTree`. -/
def InputTree.depth {n : ℕ} : InputTree n → ℕ
  | .leaf _ _ => 0
  | .queryA _ b0 b1 => 1 + max b0.depth b1.depth
  | .queryB _ b0 b1 => 1 + max b0.depth b1.depth

/-- Leaf output `(outSet, outVal)` reached by `(A, B)` on `T`. -/
def InputTree.evalLeaf {n : ℕ} : InputTree n →
    (Fin n → Fin n → ZMod 2) → (Fin n → Fin n → ZMod 2) →
    Finset (Fin n × Fin n) × (Fin n × Fin n → ZMod 2)
  | .leaf outSet outVal, _, _ => (outSet, outVal)
  | .queryA pq b0 b1, A, B => if A pq.1 pq.2 = 0 then b0.evalLeaf A B else b1.evalLeaf A B
  | .queryB pq b0 b1, A, B => if B pq.1 pq.2 = 0 then b0.evalLeaf A B else b1.evalLeaf A B


private noncomputable def cylSet {n : ℕ} (QA QB : Finset (Fin n × Fin n))
    (a₀ b₀ : Fin n × Fin n → ZMod 2) :
    Finset ((Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2)) :=
  Finset.univ.filter fun p =>
    (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧ (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q)

private lemma mem_cylSet {n : ℕ} {QA QB : Finset (Fin n × Fin n)}
    {a₀ b₀ : Fin n × Fin n → ZMod 2}
    {p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2)} :
    p ∈ cylSet QA QB a₀ b₀ ↔
      (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧ (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q) := by
  simp [cylSet]

private noncomputable def treeGoodSet {n : ℕ} (k : ℕ) (T : InputTree n)
    (QA QB : Finset (Fin n × Fin n)) (a₀ b₀ : Fin n × Fin n → ZMod 2) :
    Finset ((Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2)) :=
  (cylSet QA QB a₀ b₀).filter fun p =>
    IsBiRigid (n / 16) (n / 16) p.1 ∧
    IsBiRigid (n / 16) (n / 16) p.2 ∧
    k ≤ (T.evalLeaf p.1 p.2).1.card ∧
    ∀ ij ∈ (T.evalLeaf p.1 p.2).1,
      (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = (T.evalLeaf p.1 p.2).2 ij

private lemma mem_treeGoodSet {n k : ℕ} {T : InputTree n}
    {QA QB : Finset (Fin n × Fin n)} {a₀ b₀ : Fin n × Fin n → ZMod 2}
    {p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2)} :
    p ∈ treeGoodSet k T QA QB a₀ b₀ ↔
      ((∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧ (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q)) ∧
      IsBiRigid (n / 16) (n / 16) p.1 ∧
      IsBiRigid (n / 16) (n / 16) p.2 ∧
      k ≤ (T.evalLeaf p.1 p.2).1.card ∧
      ∀ ij ∈ (T.evalLeaf p.1 p.2).1,
        (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = (T.evalLeaf p.1 p.2).2 ij := by
  simp [treeGoodSet, mem_cylSet]

private theorem inputTree_good_card_on_cyl_le {n : ℕ} (hn : 32 ≤ n)
    (r k : ℕ) (hk : 96 * r ≤ k) (T : InputTree n) :
    ∀ (QA QB : Finset (Fin n × Fin n)) (a₀ b₀ : Fin n × Fin n → ZMod 2),
      QA.card + QB.card + T.depth ≤ (n / 16 + 1) * Nat.sqrt (k / 2) →
      2 ^ r * (treeGoodSet k T QA QB a₀ b₀).card ≤ (cylSet QA QB a₀ b₀).card := by
  induction T with
  | leaf outSet outVal =>
    intro QA QB a₀ b₀ hBudget
    by_cases hOut : k ≤ outSet.card
    · simp only [InputTree.depth, Nat.add_zero] at hBudget
      have hcyl := cylinder_biRigid_agree_le hn QA QB outSet a₀ b₀ outVal r k hk hOut hBudget
      have hEq : treeGoodSet k (InputTree.leaf outSet outVal) QA QB a₀ b₀ =
          Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
            IsBiRigid (n / 16) (n / 16) p.1 ∧ IsBiRigid (n / 16) (n / 16) p.2 ∧
            (∀ q ∈ QA, p.1 q.1 q.2 = a₀ q) ∧ (∀ q ∈ QB, p.2 q.1 q.2 = b₀ q) ∧
            ∀ ij ∈ outSet, (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = outVal ij := by
        refine Finset.ext fun p => ?_
        rw [mem_treeGoodSet, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, InputTree.evalLeaf, hOut]
        tauto
      rw [hEq]
      exact hcyl
    · have hemp : treeGoodSet k (InputTree.leaf outSet outVal) QA QB a₀ b₀ = ∅ := by
        refine Finset.ext fun p => ?_
        rw [mem_treeGoodSet]
        simp [InputTree.evalLeaf, hOut]
      rw [hemp]
      simp
  | queryA pq b0 b1 ih0 ih1 =>
    intro QA QB a₀ b₀ hBudget
    simp only [InputTree.depth] at hBudget
    by_cases hpq : pq ∈ QA
    · rcases zmod2_eq_zero_or_one (a₀ pq) with ha0 | ha1
      · have hEq : treeGoodSet k (.queryA pq b0 b1) QA QB a₀ b₀ =
            treeGoodSet k b0 QA QB a₀ b₀ := by
          refine Finset.ext fun p => ?_
          rw [mem_treeGoodSet, mem_treeGoodSet]
          simp only [InputTree.evalLeaf]
          constructor
          · intro h
            have hp0 : p.1 pq.1 pq.2 = 0 := (h.1.1 pq hpq).trans ha0
            simpa [hp0] using h
          · intro h
            have hp0 : p.1 pq.1 pq.2 = 0 := (h.1.1 pq hpq).trans ha0
            simpa [hp0] using h
        rw [hEq]
        exact ih0 QA QB a₀ b₀ (by omega)
      · have hEq : treeGoodSet k (.queryA pq b0 b1) QA QB a₀ b₀ =
            treeGoodSet k b1 QA QB a₀ b₀ := by
          refine Finset.ext fun p => ?_
          rw [mem_treeGoodSet, mem_treeGoodSet]
          simp only [InputTree.evalLeaf]
          constructor
          · intro h
            have hp1 : p.1 pq.1 pq.2 ≠ 0 := by
              rw [(h.1.1 pq hpq).trans ha1]; exact one_ne_zero
            simpa [hp1] using h
          · intro h
            have hp1 : p.1 pq.1 pq.2 ≠ 0 := by
              rw [(h.1.1 pq hpq).trans ha1]; exact one_ne_zero
            simpa [hp1] using h
        rw [hEq]
        exact ih1 QA QB a₀ b₀ (by omega)
    · let a_z : Fin n × Fin n → ZMod 2 := fun q => if q = pq then 0 else a₀ q
      let a_o : Fin n × Fin n → ZMod 2 := fun q => if q = pq then 1 else a₀ q
      have hcard_ins : (insert pq QA).card = QA.card + 1 := Finset.card_insert_of_notMem hpq
      have h0_bound := ih0 (insert pq QA) QB a_z b₀ (by rw [hcard_ins]; omega)
      have h1_bound := ih1 (insert pq QA) QB a_o b₀ (by rw [hcard_ins]; omega)
      have hCyl_split :
          (cylSet (insert pq QA) QB a_z b₀).card + (cylSet (insert pq QA) QB a_o b₀).card =
            (cylSet QA QB a₀ b₀).card := by
        have h0 : cylSet (insert pq QA) QB a_z b₀ =
            (cylSet QA QB a₀ b₀).filter (fun p => p.1 pq.1 pq.2 = 0) := by
          refine Finset.ext fun p => ?_
          rw [mem_cylSet, Finset.mem_filter, mem_cylSet]
          simp only [Finset.mem_insert, forall_eq_or_imp, a_z, ↓reduceIte]
          constructor
          · rintro ⟨⟨h0', hQA⟩, hQB⟩
            exact ⟨⟨fun q hq => by
              have := hQA q hq; simpa [show q ≠ pq from fun h => hpq (h ▸ hq)] using this, hQB⟩, h0'⟩
          · rintro ⟨⟨hQA, hQB⟩, h0'⟩
            exact ⟨⟨h0', fun q hq => by
              simp [show q ≠ pq from fun h => hpq (h ▸ hq), hQA q hq]⟩, hQB⟩
        have h1 : cylSet (insert pq QA) QB a_o b₀ =
            (cylSet QA QB a₀ b₀).filter (fun p => ¬ p.1 pq.1 pq.2 = 0) := by
          refine Finset.ext fun p => ?_
          rw [mem_cylSet, Finset.mem_filter, mem_cylSet]
          simp only [Finset.mem_insert, forall_eq_or_imp, a_o, ↓reduceIte]
          constructor
          · rintro ⟨⟨h1', hQA⟩, hQB⟩
            refine ⟨⟨fun q hq => by
              have := hQA q hq; simpa [show q ≠ pq from fun h => hpq (h ▸ hq)] using this, hQB⟩,
              by rw [h1']; exact one_ne_zero⟩
          · rintro ⟨⟨hQA, hQB⟩, hne0⟩
            have h1' : p.1 pq.1 pq.2 = 1 := (zmod2_eq_zero_or_one _).resolve_left hne0
            exact ⟨⟨h1', fun q hq => by
              simp [show q ≠ pq from fun h => hpq (h ▸ hq), hQA q hq]⟩, hQB⟩
        rw [h0, h1]
        exact card_filter_add_not (cylSet QA QB a₀ b₀) (fun p => p.1 pq.1 pq.2 = 0)
      have hGood_sub : treeGoodSet k (.queryA pq b0 b1) QA QB a₀ b₀ ⊆
          treeGoodSet k b0 (insert pq QA) QB a_z b₀ ∪
            treeGoodSet k b1 (insert pq QA) QB a_o b₀ := by
        refine Finset.subset_iff.mpr fun p hp => ?_
        rw [mem_treeGoodSet] at hp
        simp only [InputTree.evalLeaf] at hp
        rcases zmod2_eq_zero_or_one (p.1 pq.1 pq.2) with h0' | h1'
        · apply Finset.mem_union_left
          rw [mem_treeGoodSet]
          simp only [h0', ↓reduceIte] at hp
          refine ⟨⟨?_, hp.1.2⟩, hp.2⟩
          simp only [Finset.mem_insert, forall_eq_or_imp, a_z, ↓reduceIte]
          exact ⟨h0', fun q hq => by simp [show q ≠ pq from fun h => hpq (h ▸ hq), hp.1.1 q hq]⟩
        · apply Finset.mem_union_right
          rw [mem_treeGoodSet]
          have hne0 : p.1 pq.1 pq.2 ≠ 0 := by rw [h1']; exact one_ne_zero
          simp only [hne0, ↓reduceIte] at hp
          refine ⟨⟨?_, hp.1.2⟩, hp.2⟩
          simp only [Finset.mem_insert, forall_eq_or_imp, a_o, ↓reduceIte]
          exact ⟨h1', fun q hq => by simp [show q ≠ pq from fun h => hpq (h ▸ hq), hp.1.1 q hq]⟩
      have hGood_le := (Finset.card_le_card hGood_sub).trans (Finset.card_union_le _ _)
      calc
        2 ^ r * (treeGoodSet k (.queryA pq b0 b1) QA QB a₀ b₀).card
          ≤ 2 ^ r * ((treeGoodSet k b0 (insert pq QA) QB a_z b₀).card +
              (treeGoodSet k b1 (insert pq QA) QB a_o b₀).card) :=
            Nat.mul_le_mul_left _ hGood_le
        _ = 2 ^ r * (treeGoodSet k b0 (insert pq QA) QB a_z b₀).card +
            2 ^ r * (treeGoodSet k b1 (insert pq QA) QB a_o b₀).card := Nat.mul_add _ _ _
        _ ≤ (cylSet (insert pq QA) QB a_z b₀).card + (cylSet (insert pq QA) QB a_o b₀).card :=
            Nat.add_le_add h0_bound h1_bound
        _ = (cylSet QA QB a₀ b₀).card := hCyl_split
  | queryB pq b0 b1 ih0 ih1 =>
    intro QA QB a₀ b₀ hBudget
    simp only [InputTree.depth] at hBudget
    by_cases hpq : pq ∈ QB
    · rcases zmod2_eq_zero_or_one (b₀ pq) with hb0 | hb1
      · have hEq : treeGoodSet k (.queryB pq b0 b1) QA QB a₀ b₀ =
            treeGoodSet k b0 QA QB a₀ b₀ := by
          refine Finset.ext fun p => ?_
          rw [mem_treeGoodSet, mem_treeGoodSet]
          simp only [InputTree.evalLeaf]
          constructor
          · intro h
            have hp0 : p.2 pq.1 pq.2 = 0 := (h.1.2 pq hpq).trans hb0
            simpa [hp0] using h
          · intro h
            have hp0 : p.2 pq.1 pq.2 = 0 := (h.1.2 pq hpq).trans hb0
            simpa [hp0] using h
        rw [hEq]
        exact ih0 QA QB a₀ b₀ (by omega)
      · have hEq : treeGoodSet k (.queryB pq b0 b1) QA QB a₀ b₀ =
            treeGoodSet k b1 QA QB a₀ b₀ := by
          refine Finset.ext fun p => ?_
          rw [mem_treeGoodSet, mem_treeGoodSet]
          simp only [InputTree.evalLeaf]
          constructor
          · intro h
            have hp1 : p.2 pq.1 pq.2 ≠ 0 := by
              rw [(h.1.2 pq hpq).trans hb1]; exact one_ne_zero
            simpa [hp1] using h
          · intro h
            have hp1 : p.2 pq.1 pq.2 ≠ 0 := by
              rw [(h.1.2 pq hpq).trans hb1]; exact one_ne_zero
            simpa [hp1] using h
        rw [hEq]
        exact ih1 QA QB a₀ b₀ (by omega)
    · let b_z : Fin n × Fin n → ZMod 2 := fun q => if q = pq then 0 else b₀ q
      let b_o : Fin n × Fin n → ZMod 2 := fun q => if q = pq then 1 else b₀ q
      have hcard_ins : (insert pq QB).card = QB.card + 1 := Finset.card_insert_of_notMem hpq
      have h0_bound := ih0 QA (insert pq QB) a₀ b_z (by rw [hcard_ins]; omega)
      have h1_bound := ih1 QA (insert pq QB) a₀ b_o (by rw [hcard_ins]; omega)
      have hCyl_split :
          (cylSet QA (insert pq QB) a₀ b_z).card + (cylSet QA (insert pq QB) a₀ b_o).card =
            (cylSet QA QB a₀ b₀).card := by
        have h0 : cylSet QA (insert pq QB) a₀ b_z =
            (cylSet QA QB a₀ b₀).filter (fun p => p.2 pq.1 pq.2 = 0) := by
          refine Finset.ext fun p => ?_
          rw [mem_cylSet, Finset.mem_filter, mem_cylSet]
          simp only [Finset.mem_insert, forall_eq_or_imp, b_z, ↓reduceIte]
          constructor
          · rintro ⟨hQA, h0', hQB⟩
            exact ⟨⟨hQA, fun q hq => by
              have := hQB q hq; simpa [show q ≠ pq from fun h => hpq (h ▸ hq)] using this⟩, h0'⟩
          · rintro ⟨⟨hQA, hQB⟩, h0'⟩
            exact ⟨hQA, h0', fun q hq => by
              simp [show q ≠ pq from fun h => hpq (h ▸ hq), hQB q hq]⟩
        have h1 : cylSet QA (insert pq QB) a₀ b_o =
            (cylSet QA QB a₀ b₀).filter (fun p => ¬ p.2 pq.1 pq.2 = 0) := by
          refine Finset.ext fun p => ?_
          rw [mem_cylSet, Finset.mem_filter, mem_cylSet]
          simp only [Finset.mem_insert, forall_eq_or_imp, b_o, ↓reduceIte]
          constructor
          · rintro ⟨hQA, h1', hQB⟩
            refine ⟨⟨hQA, fun q hq => by
              have := hQB q hq; simpa [show q ≠ pq from fun h => hpq (h ▸ hq)] using this⟩,
              by rw [h1']; exact one_ne_zero⟩
          · rintro ⟨⟨hQA, hQB⟩, hne0⟩
            have h1' : p.2 pq.1 pq.2 = 1 := (zmod2_eq_zero_or_one _).resolve_left hne0
            exact ⟨hQA, h1', fun q hq => by
              simp [show q ≠ pq from fun h => hpq (h ▸ hq), hQB q hq]⟩
        rw [h0, h1]
        exact card_filter_add_not (cylSet QA QB a₀ b₀) (fun p => p.2 pq.1 pq.2 = 0)
      have hGood_sub : treeGoodSet k (.queryB pq b0 b1) QA QB a₀ b₀ ⊆
          treeGoodSet k b0 QA (insert pq QB) a₀ b_z ∪
            treeGoodSet k b1 QA (insert pq QB) a₀ b_o := by
        refine Finset.subset_iff.mpr fun p hp => ?_
        rw [mem_treeGoodSet] at hp
        simp only [InputTree.evalLeaf] at hp
        rcases zmod2_eq_zero_or_one (p.2 pq.1 pq.2) with h0' | h1'
        · apply Finset.mem_union_left
          rw [mem_treeGoodSet]
          simp only [h0', ↓reduceIte] at hp
          refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
          simp only [Finset.mem_insert, forall_eq_or_imp, b_z, ↓reduceIte]
          exact ⟨h0', fun q hq => by simp [show q ≠ pq from fun h => hpq (h ▸ hq), hp.1.2 q hq]⟩
        · apply Finset.mem_union_right
          rw [mem_treeGoodSet]
          have hne0 : p.2 pq.1 pq.2 ≠ 0 := by rw [h1']; exact one_ne_zero
          simp only [hne0, ↓reduceIte] at hp
          refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
          simp only [Finset.mem_insert, forall_eq_or_imp, b_o, ↓reduceIte]
          exact ⟨h1', fun q hq => by simp [show q ≠ pq from fun h => hpq (h ▸ hq), hp.1.2 q hq]⟩
      have hGood_le := (Finset.card_le_card hGood_sub).trans (Finset.card_union_le _ _)
      calc
        2 ^ r * (treeGoodSet k (.queryB pq b0 b1) QA QB a₀ b₀).card
          ≤ 2 ^ r * ((treeGoodSet k b0 QA (insert pq QB) a₀ b_z).card +
              (treeGoodSet k b1 QA (insert pq QB) a₀ b_o).card) :=
            Nat.mul_le_mul_left _ hGood_le
        _ = 2 ^ r * (treeGoodSet k b0 QA (insert pq QB) a₀ b_z).card +
            2 ^ r * (treeGoodSet k b1 QA (insert pq QB) a₀ b_o).card := Nat.mul_add _ _ _
        _ ≤ (cylSet QA (insert pq QB) a₀ b_z).card + (cylSet QA (insert pq QB) a₀ b_o).card :=
            Nat.add_le_add h0_bound h1_bound
        _ = (cylSet QA QB a₀ b₀).card := hCyl_split

/-- Root-level `InputTree` agreement bound across the entire `2 ^ (2 n²)` matrix-pair universe:
if `T.depth ≤ (n / 16 + 1) * Nat.sqrt (k / 2)` and `96 * r ≤ k`, at most `2 ^ (2 n² - r)` birigid
pairs `(A, B)` reach a leaf of `T` with `k ≤ outSet.card` and `(A * B)|_{outSet} = outVal`. -/
theorem inputTree_good_card_le {n : ℕ} (hn : 32 ≤ n)
    (r k : ℕ) (hk : 96 * r ≤ k) (T : InputTree n)
    (hDepth : T.depth ≤ (n / 16 + 1) * Nat.sqrt (k / 2)) :
    2 ^ r *
      (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
        IsBiRigid (n / 16) (n / 16) p.1 ∧
        IsBiRigid (n / 16) (n / 16) p.2 ∧
        k ≤ (T.evalLeaf p.1 p.2).1.card ∧
        ∀ ij ∈ (T.evalLeaf p.1 p.2).1,
          (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = (T.evalLeaf p.1 p.2).2 ij).card ≤
      2 ^ (2 * (n * n)) := by
  have hroot := inputTree_good_card_on_cyl_le hn r k hk T ∅ ∅ (fun _ => 0) (fun _ => 0)
    (by simpa using hDepth)
  have huniv : (cylSet (n := n) ∅ ∅ (fun _ => 0) (fun _ => 0)).card = 2 ^ (2 * (n * n)) := by
    have hEqU : cylSet (n := n) ∅ ∅ (fun _ => 0) (fun _ => 0) = Finset.univ := by
      refine Finset.ext fun p => ?_
      rw [mem_cylSet]; simp
    rw [hEqU, Finset.card_univ]
    simp [Fintype.card_prod, ZMod.card, pow_mul, two_mul, pow_add]
  rw [huniv] at hroot
  have hEq :
      (Finset.univ.filter fun p : (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) =>
        IsBiRigid (n / 16) (n / 16) p.1 ∧
        IsBiRigid (n / 16) (n / 16) p.2 ∧
        k ≤ (T.evalLeaf p.1 p.2).1.card ∧
        ∀ ij ∈ (T.evalLeaf p.1 p.2).1,
          (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) = (T.evalLeaf p.1 p.2).2 ij) =
      treeGoodSet k T ∅ ∅ (fun _ => 0) (fun _ => 0) := by
    refine Finset.ext fun p => ?_
    rw [Finset.mem_filter, mem_treeGoodSet]
    simp
  rw [hEq]
  exact hroot

/-! ## Section 4: Shift + Branching Word-RAM Workspace Semantics, Epoch Slicing, and Lower Bounds -/

private def nonzeroOutCount {W : ℕ} (n : ℕ) (m : Int → BitVec W) : ℕ :=
  ((Finset.range (n * n)).filter fun idx =>
    m (((1 + 2 * (n * n) + idx : ℕ) : Int)) ≠ 0).card

private lemma nonzeroOutCount_write_le {W : ℕ} (n : ℕ) (m : Int → BitVec W)
    (dst : Int) (v : BitVec W) :
    nonzeroOutCount n (fun x => if x = dst then v else m x) ≤ nonzeroOutCount n m + 1 := by
  let S₀ := (Finset.range (n * n)).filter fun idx =>
    m (((1 + 2 * (n * n) + idx : ℕ) : Int)) ≠ 0
  let S₁ := (Finset.range (n * n)).filter fun idx =>
    (if (((1 + 2 * (n * n) + idx : ℕ) : Int)) = dst then v
     else m (((1 + 2 * (n * n) + idx : ℕ) : Int))) ≠ 0
  let hitIdx : ℕ := (dst - ((1 + 2 * (n * n) : ℕ) : Int)).toNat
  have hsub : S₁ ⊆ insert hitIdx S₀ := by
    refine Finset.subset_iff.mpr fun idx hidx => ?_
    rcases Finset.mem_filter.mp hidx with ⟨hrng, hne0⟩
    by_cases heq : (((1 + 2 * (n * n) + idx : ℕ) : Int)) = dst
    · have hhit : idx = hitIdx := by dsimp [hitIdx]; rw [← heq]; omega
      exact Finset.mem_insert.mpr (Or.inl hhit)
    · simp only [heq, ↓reduceIte] at hne0
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hrng, hne0⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le hitIdx S₀)

private lemma execStd_nonzeroOutCount_le {W : ℕ} (n : ℕ) (P : List StdInstr) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) {res : Bool × (Int → BitVec W)},
      execStd P t pc m = some res →
      nonzeroOutCount n res.2 + 1 ≤ nonzeroOutCount n m + t
  | 0, _, _, _, h => by simp [execStd] at h
  | t + 1, pc, m, res, h => by
    simp only [execStd] at h
    cases hpc : P.getD pc .reject with
    | one i =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i 1; omega
    | const i c =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i (BitVec.ofNat W c); omega
    | add i j k =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i (m j + m k); omega
    | sub i j k =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i (m j - m k); omega
    | mul i j k =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i (m j * m k); omega
    | udiv i j k =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i (BitVec.ofNat W ((m j).toNat / (m k).toNat)); omega
    | bitAnd i j k =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i (m j &&& m k); omega
    | bitOr i j k =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i (m j ||| m k); omega
    | bitXor i j k =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i (m j ^^^ m k); omega
    | shl i j k =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i (m j <<< (m k).toNat); omega
    | shr i j k =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i (m j >>> (m k).toNat); omega
    | load i j =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m i (m (m j).toInt); omega
    | store i j =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (pc + 1) _ h
      have hw := nonzeroOutCount_write_le n m (m i).toInt (m j); omega
    | bltz i l =>
      simp only [hpc] at h
      have ih := execStd_nonzeroOutCount_le n P t (if (m i).toInt < 0 then l else pc + 1) m h
      omega
    | accept =>
      simp only [hpc, Option.some.injEq] at h
      subst h; dsimp only; omega
    | reject =>
      simp only [hpc, Option.some.injEq] at h
      subst h; dsimp only; omega

private lemma length_rowByRow_sq {n : ℕ} (M : Fin n → Fin n → Int) :
    (rowByRow M).length = n * n := by
  unfold rowByRow rowByRowRect
  have hg : ∀ (m : ℕ) (F : Fin m → Fin n → Int),
      ((List.ofFn fun u : Fin m => List.ofFn fun v : Fin n => F u v).flatten).length = m * n := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro F
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
        ih (fun a b => F a.succ b), Nat.succ_mul, add_comm]
  exact hg n M

/-- **Unconditional `n² + 1 ≤ t` Step Lower Bound for Unrestricted `StdInstr` Matrix Multipliers**:
Every `StdInstr` program solving `{0, 1}` `n × n` `IntMatMulProblem` at any word length `W : ℕ`
(with arbitrary shifts, divisions, indirect addressing, branching, and unrestricted read/write
memory) requires at least `n ^ 2 + 1` execution steps. -/
theorem intMatMul_solvedByStd_steps_ge_sq {n W t : ℕ}
    (P : List StdInstr)
    (hSol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedByStd (n := n) (A, B) P W t) :
    n ^ 2 + 1 ≤ t := by
  by_cases hn0 : n = 0
  · subst hn0
    let E0 : Fin 0 → Fin 0 → Int := fun i => i.elim0
    rcases hSol E0 E0 (fun i => i.elim0) (fun k => k.elim0) with ⟨_, _, hex, _, _⟩
    rcases t with _ | t'
    · simp [execStd] at hex
    · simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let A_id : Fin n → Fin n → Int := fun i k => if i = k then 1 else 0
    let B_ones : Fin n → Fin n → Int := fun _ _ => 1
    have hA_bin : ∀ i k, A_id i k = 0 ∨ A_id i k = 1 := fun i k => by
      dsimp [A_id]; by_cases h : i = k <;> simp [h]
    have hB_bin : ∀ k j, B_ones k j = 0 ∨ B_ones k j = 1 := fun _ _ => Or.inr rfl
    rcases hSol A_id B_ones hA_bin hB_bin with ⟨_, m_f, hex, _, hout⟩
    let ws := (n : Int) :: IntMatMulProblem.input (A_id, B_ones)
    have hin_len : (IntMatMulProblem.input (A_id, B_ones)).length = 2 * (n * n) := by
      dsimp [IntMatMulProblem]
      rw [List.length_append, length_rowByRow_sq, length_rowByRow_sq, two_mul]
    have hws_len : ws.length = 1 + 2 * (n * n) := by
      change (IntMatMulProblem.input (A_id, B_ones)).length + 1 = 1 + 2 * (n * n)
      rw [hin_len]; omega
    have hm₀_zero : nonzeroOutCount n (loadWords W ws) = 0 := by
      unfold nonzeroOutCount
      suffices hemp : ((Finset.range (n * n)).filter fun idx =>
          loadWords W ws (((1 + 2 * (n * n) + idx : ℕ) : Int)) ≠ 0) = ∅ by
        rw [hemp]; rfl
      refine Finset.ext fun idx => ?_
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      intro _
      unfold loadWords
      have hnn : ¬ (((1 + 2 * (n * n) + idx : ℕ) : Int) < 0) := by omega
      simp only [hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
      have hnone : ws[1 + 2 * (n * n) + idx]? = none :=
        List.getElem?_eq_none (by rw [hws_len]; omega)
      rw [hnone]
      rfl
    have hmf_all : nonzeroOutCount n m_f = n * n := by
      unfold nonzeroOutCount
      suffices hall : ((Finset.range (n * n)).filter fun idx =>
          m_f (((1 + 2 * (n * n) + idx : ℕ) : Int)) ≠ 0) = Finset.range (n * n) by
        rw [hall, Finset.card_range]
      refine Finset.ext fun idx => ?_
      simp only [Finset.mem_filter, and_iff_left_iff_imp, Finset.mem_range]
      intro hlt
      let i : Fin n := ⟨idx / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr hlt⟩
      let j : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
      have hidx_eq : i.1 * n + j.1 = idx := by
        change (idx / n) * n + idx % n = idx
        rw [Nat.mul_comm (idx / n) n, Nat.div_add_mod]
      have hout_ij :
          (m_f (((1 + (IntMatMulProblem.input (A_id, B_ones)).length +
            (i.1 * n + j.1) : ℕ) : Int))).toInt =
            ∑ k : Fin n, A_id i k * B_ones k j := hout i j
      rw [hin_len, hidx_eq] at hout_ij
      have hsum1 : (∑ k : Fin n, A_id i k * B_ones k j) = 1 := by
        dsimp [A_id, B_ones]; simp
      rw [hsum1] at hout_ij
      intro hzero
      rw [hzero] at hout_ij
      have h0_int : (0 : BitVec W).toInt = 0 := by simp
      omega
    have hstep := execStd_nonzeroOutCount_le n P t 0 (loadWords W ws) hex
    change nonzeroOutCount n m_f + 1 ≤ nonzeroOutCount n (loadWords W ws) + t at hstep
    rw [hm₀_zero, hmf_all] at hstep
    rw [sq]
    omega

/-! ### Workspace-Bounded `StdInstr` Semantics and Continuation-Passing Epoch Trees -/

/-- Whether integer address `a` lies in the `n × n` `IntMatMulProblem` input region `1 .. 2 n²`. -/
def isMatMulInAddr (n : ℕ) (a : Int) : Bool :=
  decide (1 ≤ a ∧ a ≤ ((2 * (n * n) : ℕ) : Int))

/-- Whether integer address `a` lies in the `n × n` `IntMatMulProblem` output region
`1 + 2 n² .. 3 n²`. -/
def isMatMulOutAddr (n : ℕ) (a : Int) : Bool :=
  decide (((1 + 2 * (n * n) : ℕ) : Int) ≤ a ∧ a ≤ ((3 * (n * n) : ℕ) : Int))

/-- Single-cell write under read-only-input, write-once-output workspace discipline `Work`. -/
def writeStdWorkspace (Work : Finset Int) (n : ℕ) {W : ℕ}
    (pc : ℕ) (m : Int → BitVec W) (written : Finset Int)
    (dst : Int) (v : BitVec W) :
    Option (ℕ × (Int → BitVec W) × Finset Int) :=
  if dst ∈ Work then
    some (pc + 1, (fun x => if x = dst then v else m x), written)
  else if isMatMulOutAddr n dst && decide (dst ∉ written) then
    some (pc + 1, (fun x => if x = dst then v else m x), insert dst written)
  else
    none

/-- Single non-halting `StdInstr` transition under workspace `Work`: reads are forbidden from
`isMatMulOutAddr n`, and writes must target either `Work` or an unwritten cell in
`isMatMulOutAddr n`. -/
def stepStdWorkspace (Work : Finset Int) (n : ℕ) {W : ℕ} (P : List StdInstr)
    (pc : ℕ) (m : Int → BitVec W) (written : Finset Int) :
    Option (ℕ × (Int → BitVec W) × Finset Int) :=
  let ok (a : Int) : Bool := !isMatMulOutAddr n a
  let wr := writeStdWorkspace Work n pc m written
  match P.getD pc .reject with
  | .one i => wr i 1
  | .const i c => wr i (BitVec.ofNat W c)
  | .add i j k => if ok j && ok k then wr i (m j + m k) else none
  | .sub i j k => if ok j && ok k then wr i (m j - m k) else none
  | .mul i j k => if ok j && ok k then wr i (m j * m k) else none
  | .udiv i j k =>
      if ok j && ok k then wr i (BitVec.ofNat W ((m j).toNat / (m k).toNat)) else none
  | .bitAnd i j k => if ok j && ok k then wr i (m j &&& m k) else none
  | .bitOr i j k => if ok j && ok k then wr i (m j ||| m k) else none
  | .bitXor i j k => if ok j && ok k then wr i (m j ^^^ m k) else none
  | .shl i j k => if ok j && ok k then wr i (m j <<< (m k).toNat) else none
  | .shr i j k => if ok j && ok k then wr i (m j >>> (m k).toNat) else none
  | .load i j =>
      if ok j && ok (m j).toInt then wr i (m (m j).toInt) else none
  | .store i j =>
      if ok i && ok j then wr (m i).toInt (m j) else none
  | .bltz i l =>
      if ok i then some (if (m i).toInt < 0 then l else pc + 1, m, written) else none
  | .accept | .reject => none

/-- Bounded-step workspace execution tracking the set `written` of committed output addresses. -/
def execStdWorkspaceFull (Work : Finset Int) (n : ℕ) {W : ℕ} (P : List StdInstr) :
    (t pc : ℕ) → (m : Int → BitVec W) → (written : Finset Int) →
    Option (Bool × (Int → BitVec W) × Finset Int)
  | 0, _, _, _ => none
  | t + 1, pc, m, written =>
    match P.getD pc .reject with
    | .accept => some (true, m, written)
    | .reject => some (false, m, written)
    | _ =>
      match stepStdWorkspace Work n P pc m written with
      | some (pc', m', written') => execStdWorkspaceFull Work n P t pc' m' written'
      | none => none

/-- `P` solves `n × n` `IntMatMulProblem` instance `(A, B)` in `t` steps on `W`-bit words using
read/write workspace `Work : Finset Int` (disjoint from input and output arrays), read-only input,
and write-once output. -/
def IntMatMulSolvedByStdWorkspace (Work : Finset Int) {n : ℕ}
    (A B : Fin n → Fin n → Int) (P : List StdInstr) (W t : ℕ) : Prop :=
  (∀ a ∈ Work, isMatMulInAddr n a = false ∧ isMatMulOutAddr n a = false) ∧
  ∃ m written_f,
    execStdWorkspaceFull Work n P t 0
      (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) ∅ =
      some (true, m, written_f) ∧
    IntMatMulProblem.output (A, B)
      (fun a => (m ((1 + (IntMatMulProblem.input (A, B)).length + a : ℕ) : Int)).toInt)

private lemma writeStdWorkspace_props {W n : ℕ} (Work : Finset Int)
    (pc : ℕ) (m : Int → BitVec W) (written : Finset Int) (dst : Int) (v : BitVec W)
    {pc' : ℕ} {m' : Int → BitVec W} {written' : Finset Int}
    (hwr : writeStdWorkspace Work n pc m written dst v = some (pc', m', written')) :
    pc' = pc + 1 ∧
    m' = (fun x => if x = dst then v else m x) ∧
    written ⊆ written' ∧
    (∀ a : Int, isMatMulOutAddr n a = false → a ∉ Work → m' a = m a) ∧
    ((dst ∈ Work ∧ written' = written) ∨
      (dst ∉ Work ∧ isMatMulOutAddr n dst = true ∧ dst ∉ written ∧
        written' = insert dst written)) := by
  unfold writeStdWorkspace at hwr
  by_cases hW : dst ∈ Work
  · simp only [hW, ↓reduceIte, Option.some.injEq] at hwr
    rcases Prod.mk.inj hwr with ⟨h1, h2⟩
    rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
    subst h1 h2a h2b
    refine ⟨rfl, rfl, Finset.Subset.refl _, fun a _ haNW => ?_, Or.inl ⟨hW, rfl⟩⟩
    have hne : a ≠ dst := fun h => haNW (h ▸ hW)
    simp [hne]
  · simp only [hW, ↓reduceIte] at hwr
    cases hO : (isMatMulOutAddr n dst && decide (dst ∉ written)) with
    | false =>
      rw [hO] at hwr
      cases hwr
    | true =>
      rw [hO] at hwr
      simp only [↓reduceIte, Option.some.injEq] at hwr
      rcases Prod.mk.inj hwr with ⟨h1, h2⟩
      rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
      subst h1 h2a h2b
      rcases Bool.and_eq_true_iff.mp hO with ⟨hdstOut, hdstNotW⟩
      have hnotMem : dst ∉ written := of_decide_eq_true hdstNotW
      refine ⟨rfl, rfl, Finset.subset_insert _ _, fun a haNO _ => ?_,
        Or.inr ⟨hW, hdstOut, hnotMem, rfl⟩⟩
      have hne : a ≠ dst := fun h => by
        rw [h, hdstOut] at haNO; cases haNO
      simp [hne]

private lemma stepStdWorkspace_props {W n : ℕ} (Work : Finset Int) (P : List StdInstr)
    (pc : ℕ) (m : Int → BitVec W) (written : Finset Int)
    {pc' : ℕ} {m' : Int → BitVec W} {written' : Finset Int}
    (hst : stepStdWorkspace Work n P pc m written = some (pc', m', written')) :
    (∀ t : ℕ, execStd P (t + 1) pc m = execStd P t pc' m') ∧
    written ⊆ written' ∧
    ((m' = m ∧ written' = written) ∨
      ∃ (dst : Int) (v : BitVec W),
        writeStdWorkspace Work n pc m written dst v = some (pc', m', written')) := by
  have hfrom_wr : ∀ (dst : Int) (v : BitVec W),
      writeStdWorkspace Work n pc m written dst v = some (pc', m', written') →
      (pc' = pc + 1 ∧ m' = (fun x => if x = dst then v else m x)) ∧
      written ⊆ written' ∧
      ((m' = m ∧ written' = written) ∨
        ∃ (d : Int) (val : BitVec W),
          writeStdWorkspace Work n pc m written d val = some (pc', m', written')) := by
    intro dst v hwr
    rcases writeStdWorkspace_props Work pc m written dst v hwr with ⟨hp, hm, hsub, _, _⟩
    exact ⟨⟨hp, hm⟩, hsub, Or.inr ⟨dst, v, hwr⟩⟩
  unfold stepStdWorkspace at hst
  dsimp only at hst
  cases hpc : P.getD pc .reject with
  | one i =>
    rw [hpc] at hst; dsimp only at hst
    rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
    exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
  | const i c =>
    rw [hpc] at hst; dsimp only at hst
    rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
    exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
  | add i j k =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
    · simp only [hok, ↓reduceIte] at hst
      rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
      exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | sub i j k =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
    · simp only [hok, ↓reduceIte] at hst
      rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
      exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | mul i j k =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
    · simp only [hok, ↓reduceIte] at hst
      rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
      exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | udiv i j k =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
    · simp only [hok, ↓reduceIte] at hst
      rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
      exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | bitAnd i j k =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
    · simp only [hok, ↓reduceIte] at hst
      rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
      exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | bitOr i j k =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
    · simp only [hok, ↓reduceIte] at hst
      rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
      exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | bitXor i j k =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
    · simp only [hok, ↓reduceIte] at hst
      rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
      exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | shl i j k =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
    · simp only [hok, ↓reduceIte] at hst
      rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
      exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | shr i j k =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
    · simp only [hok, ↓reduceIte] at hst
      rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
      exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | load i j =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n (m j).toInt)) = true
    · simp only [hok, ↓reduceIte] at hst
      rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
      exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | store i j =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : ((!isMatMulOutAddr n i) && (!isMatMulOutAddr n j)) = true
    · simp only [hok, ↓reduceIte] at hst
      rcases hfrom_wr _ _ hst with ⟨⟨rfl, rfl⟩, hsub, hor⟩
      exact ⟨fun t => by rw [execStd, hpc], hsub, hor⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | bltz i l =>
    rw [hpc] at hst; dsimp only at hst
    by_cases hok : (!isMatMulOutAddr n i) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hst
      rcases Prod.mk.inj hst with ⟨h1, h2⟩
      rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
      subst h1 h2a h2b
      exact ⟨fun t => by rw [execStd, hpc], Finset.Subset.refl _, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
  | accept => rw [hpc] at hst; cases hst
  | reject => rw [hpc] at hst; cases hst

/-- Every workspace-bounded `StdInstr` execution is a valid standard `execStd` execution with the
exact same verdict and final memory. -/
theorem execStdWorkspaceFull_imp_execStd (Work : Finset Int) (n : ℕ) {W : ℕ} (P : List StdInstr) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) (written : Finset Int)
      {verdict : Bool} {m_f : Int → BitVec W} {written_f : Finset Int},
      execStdWorkspaceFull Work n P t pc m written = some (verdict, m_f, written_f) →
      execStd P t pc m = some (verdict, m_f)
  | 0, _, _, _, _, _, _, h => by simp [execStdWorkspaceFull] at h
  | t + 1, pc, m, written, verdict, m_f, written_f, h => by
    have hnonhalt : P.getD pc .reject ≠ .accept → P.getD pc .reject ≠ .reject →
        (match stepStdWorkspace Work n P pc m written with
         | some (pc', m', written') => execStdWorkspaceFull Work n P t pc' m' written'
         | none => none) = some (verdict, m_f, written_f) →
        execStd P (t + 1) pc m = some (verdict, m_f) := by
      intro _ _ hst_ex
      cases hst : stepStdWorkspace Work n P pc m written with
      | none => simp [hst] at hst_ex
      | some st =>
        simp only [hst] at hst_ex
        rcases st with ⟨pc', m', written'⟩
        rcases stepStdWorkspace_props Work P pc m written hst with ⟨hex_eq, _, _⟩
        rw [hex_eq t]
        exact execStdWorkspaceFull_imp_execStd Work n P t pc' m' written' hst_ex
    unfold execStdWorkspaceFull at h
    cases hpc : P.getD pc .reject
    case accept =>
      rw [hpc] at h
      injection h with h'
      rcases Prod.mk.inj h' with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      unfold execStd; rw [hpc]
    case reject =>
      rw [hpc] at h
      injection h with h'
      rcases Prod.mk.inj h' with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      unfold execStd; rw [hpc]
    all_goals
      rw [hpc] at h
      exact hnonhalt (by rw [hpc]; intro hc; cases hc) (by rw [hpc]; intro hc; cases hc) h

theorem IntMatMulSolvedByStdWorkspace.toSolvedByStd {Work : Finset Int} {n : ℕ}
    {A B : Fin n → Fin n → Int} {P : List StdInstr} {W t : ℕ}
    (h : IntMatMulSolvedByStdWorkspace Work A B P W t) :
    IntMatMulProblem.SolvedByStd (n := n) (A, B) P W t := by
  rcases h with ⟨_, m, written_f, hex, hout⟩
  exact ⟨true, m, execStdWorkspaceFull_imp_execStd Work n P t 0 _ ∅ hex,
    ⟨fun _ => trivial, fun _ => rfl⟩, hout⟩

private lemma execStdWorkspaceFull_preserves_written {W n : ℕ} (Work : Finset Int)
    (hDisj : ∀ a ∈ Work, isMatMulInAddr n a = false ∧ isMatMulOutAddr n a = false)
    (P : List StdInstr) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) (written : Finset Int)
      {verdict : Bool} {m_f : Int → BitVec W} {written_f : Finset Int},
      execStdWorkspaceFull Work n P t pc m written = some (verdict, m_f, written_f) →
      (∀ a ∈ written, isMatMulOutAddr n a = true) →
      written ⊆ written_f ∧
      (∀ a ∈ written_f, isMatMulOutAddr n a = true) ∧
      (∀ a ∈ written, m_f a = m a) ∧
      (∀ a : Int, isMatMulOutAddr n a = true → a ∉ written_f → m_f a = m a)
  | 0, _, _, _, _, _, _, h, _ => by simp [execStdWorkspaceFull] at h
  | t + 1, pc, m, written, verdict, m_f, written_f, h, hWOut => by
    have hnonhalt :
        (match stepStdWorkspace Work n P pc m written with
         | some (pc', m', written') => execStdWorkspaceFull Work n P t pc' m' written'
         | none => none) = some (verdict, m_f, written_f) →
        written ⊆ written_f ∧
        (∀ a ∈ written_f, isMatMulOutAddr n a = true) ∧
        (∀ a ∈ written, m_f a = m a) ∧
        (∀ a : Int, isMatMulOutAddr n a = true → a ∉ written_f → m_f a = m a) := by
      intro hst_ex
      cases hst : stepStdWorkspace Work n P pc m written with
      | none => simp [hst] at hst_ex
      | some st =>
        simp only [hst] at hst_ex
        rcases st with ⟨pc', m', written'⟩
        rcases stepStdWorkspace_props Work P pc m written hst with ⟨_, hsub1, hcase⟩
        have hstep_inv :
            (∀ a ∈ written', isMatMulOutAddr n a = true) ∧
            (∀ a ∈ written, m' a = m a) ∧
            (∀ a : Int, isMatMulOutAddr n a = true → a ∉ written' → m' a = m a) := by
          rcases hcase with ⟨rfl, rfl⟩ | ⟨dst, v, hwr⟩
          · exact ⟨hWOut, fun _ _ => rfl, fun _ _ _ => rfl⟩
          · rcases writeStdWorkspace_props Work pc m written dst v hwr with
              ⟨_, hm', _, _, hwcase⟩
            rcases hwcase with ⟨hdstW, hw_eq⟩ | ⟨_, hdstO, hdstNW, hw_eq⟩
            · refine ⟨hw_eq ▸ hWOut, fun a ha => ?_, fun a haO _ => ?_⟩
              · have hne : a ≠ dst := fun he => by
                  have h1 := hWOut a ha; rw [he, (hDisj dst hdstW).2] at h1; cases h1
                rw [hm']; simp [hne]
              · have hne : a ≠ dst := fun he => by
                  rw [he, (hDisj dst hdstW).2] at haO; cases haO
                rw [hm']; simp [hne]
            · refine ⟨fun a ha => ?_, fun a ha => ?_, fun a _ haNot' => ?_⟩
              · rw [hw_eq] at ha
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · exact hdstO
                · exact hWOut a ha'
              · have hne : a ≠ dst := fun he => hdstNW (he ▸ ha)
                rw [hm']; simp [hne]
              · have hne : a ≠ dst := fun he =>
                  haNot' (hw_eq ▸ (he ▸ Finset.mem_insert_self _ _))
                rw [hm']; simp [hne]
        rcases hstep_inv with ⟨hWOut', hpres_w, hpres_nw⟩
        rcases execStdWorkspaceFull_preserves_written Work hDisj P t pc' m' written'
          hst_ex hWOut' with ⟨hsub2, hWOut_f, hpres_f, hunmod_f⟩
        refine ⟨hsub1.trans hsub2, hWOut_f,
          fun a ha => (hpres_f a (hsub1 ha)).trans (hpres_w a ha),
          fun a haO haNotF =>
            (hunmod_f a haO haNotF).trans (hpres_nw a haO fun h' => haNotF (hsub2 h'))⟩
    simp only [execStdWorkspaceFull] at h
    cases hpc : P.getD pc .reject
    case accept =>
      simp only [hpc, Option.some.injEq] at h
      rcases Prod.mk.inj h with ⟨_, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨Finset.Subset.refl _, hWOut, fun _ _ => rfl, fun _ _ _ => rfl⟩
    case reject =>
      simp only [hpc, Option.some.injEq] at h
      rcases Prod.mk.inj h with ⟨_, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨Finset.Subset.refl _, hWOut, fun _ _ => rfl, fun _ _ _ => rfl⟩
    all_goals
      simp only [hpc] at h
      exact hnonhalt h

private lemma pc_lt_of_execStdWorkspaceFull_true {W n : ℕ} (Work : Finset Int)
    (P : List StdInstr) {t pc : ℕ} {m m_f : Int → BitVec W} {written written_f : Finset Int}
    (h : execStdWorkspaceFull Work n P t pc m written = some (true, m_f, written_f)) :
    pc < P.length := by
  by_contra hge
  have hget : P.getD pc .reject = .reject := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  rcases t with _ | t'
  · simp [execStdWorkspaceFull] at h
  · simp only [execStdWorkspaceFull, hget, Option.some.injEq] at h
    exact Bool.false_ne_true (Prod.mk.inj h).1

private def matZMod2ToInt {n : ℕ} (M : Fin n → Fin n → ZMod 2) : Fin n → Fin n → Int :=
  fun i j => if M i j = 0 then 0 else 1

private def decodeOutAddr {n : ℕ} (hn : 0 < n) (a : Int)
    (ha : isMatMulOutAddr n a = true) : Fin n × Fin n :=
  let idx := (a - ((1 + 2 * (n * n) : ℕ) : Int)).toNat
  have hbounds : ((1 + 2 * (n * n) : ℕ) : Int) ≤ a ∧ a ≤ ((3 * (n * n) : ℕ) : Int) :=
    of_decide_eq_true ha
  have hlt : idx < n * n := by dsimp [idx]; omega
  (⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr hlt⟩, ⟨idx % n, Nat.mod_lt idx hn⟩)

private lemma decodeOutAddr_encode {n : ℕ} (hn : 0 < n) (a : Int)
    (ha : isMatMulOutAddr n a = true) :
    let ij := decodeOutAddr hn a ha
    (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int)) = a := by
  have hbounds : ((1 + 2 * (n * n) : ℕ) : Int) ≤ a ∧ a ≤ ((3 * (n * n) : ℕ) : Int) :=
    of_decide_eq_true ha
  dsimp only [decodeOutAddr]
  have hdiv : ((a - ((1 + 2 * (n * n) : ℕ) : Int)).toNat / n) * n +
      (a - ((1 + 2 * (n * n) : ℕ) : Int)).toNat % n =
      (a - ((1 + 2 * (n * n) : ℕ) : Int)).toNat := by
    rw [Nat.mul_comm _ n, Nat.div_add_mod]
  rw [hdiv]
  omega

def decodeInAddr (n : ℕ) (hn : 0 < n) (a : Int) : Option (Bool × (Fin n × Fin n)) :=
  if hIn : 1 ≤ a ∧ a ≤ ((2 * (n * n) : ℕ) : Int) then
    let idx := (a - 1).toNat
    if hA : idx < n * n then
      some (false, (⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr hA⟩, ⟨idx % n, Nat.mod_lt idx hn⟩))
    else
      let idxB := idx - n * n
      have hB : idxB < n * n := by dsimp [idxB, idx]; omega
      some (true, (⟨idxB / n, (Nat.div_lt_iff_lt_mul hn).mpr hB⟩, ⟨idxB % n, Nat.mod_lt idxB hn⟩))
  else
    none

def readCellCPS {W n : ℕ} (Work : Finset Int) (hn : 0 < n)
    (w : Work → Fin (2 ^ W)) (a : Int)
    (cont : BitVec W → InputTree n) : InputTree n :=
  if hW : a ∈ Work then
    cont (BitVec.ofNat W (w ⟨a, hW⟩).1)
  else
    match decodeInAddr n hn a with
    | some (false, pq) => InputTree.queryA pq (cont (BitVec.ofInt W 0)) (cont (BitVec.ofInt W 1))
    | some (true, pq) => InputTree.queryB pq (cont (BitVec.ofInt W 0)) (cont (BitVec.ofInt W 1))
    | none => if a = 0 then cont (BitVec.ofInt W (n : Int)) else cont 0

private lemma readCellCPS_depth_le {W n d : ℕ} (Work : Finset Int) (hn : 0 < n)
    (w : Work → Fin (2 ^ W)) (a : Int) (cont : BitVec W → InputTree n)
    (hd : ∀ v : BitVec W, (cont v).depth ≤ d) :
    (readCellCPS Work hn w a cont).depth ≤ d + 1 := by
  unfold readCellCPS
  by_cases hW : a ∈ Work
  · simp only [hW, ↓reduceDIte]; exact (hd _).trans (Nat.le_succ d)
  · simp only [hW, ↓reduceDIte]
    cases hdec : decodeInAddr n hn a with
    | none =>
      dsimp only
      by_cases h0 : a = 0 <;> simp only [h0, ↓reduceIte] <;> exact (hd _).trans (Nat.le_succ d)
    | some bpq =>
      rcases bpq with ⟨b, pq⟩
      cases b <;>
        (dsimp only [InputTree.depth];
         have h0 := hd (BitVec.ofInt W 0); have h1 := hd (BitVec.ofInt W 1); omega)

private lemma getElem?_rowByRow_local {n : ℕ} (M : Fin n → Fin n → Int) (i k : Fin n) :
    (rowByRow M)[i.1 * n + k.1]? = some (M i k) := by
  unfold rowByRow rowByRowRect
  have hg : ∀ (m : ℕ) (F : Fin m → Fin n → Int) (u : Fin m),
      ((List.ofFn fun a : Fin m => List.ofFn fun b : Fin n => F a b).flatten)[u.1 * n + k.1]? =
        some (F u k) := by
    intro m
    induction m with
    | zero => intro _ u; exact u.elim0
    | succ m ih =>
      intro F u
      rw [List.ofFn_succ, List.flatten_cons]
      refine Fin.cases ?_ ?_ u
      · simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by simp [k.2])]
        simp [k.2]
      · intro u'
        have hge : (List.ofFn fun v : Fin n => F 0 v).length ≤ u'.1 * n + n + k.1 := by
          simp; omega
        have hidx : (u'.succ).1 * n + k.1 = u'.1 * n + n + k.1 := by
          simp [Fin.val_succ, Nat.succ_mul]
        rw [hidx, List.getElem?_append_right hge]
        have hsub : u'.1 * n + n + k.1 - (List.ofFn fun v : Fin n => F 0 v).length =
            u'.1 * n + k.1 := by simp; omega
        rw [hsub]
        exact ih (fun a b => F a.succ b) u'
  exact hg n M i

private lemma readCellCPS_evalLeaf {W n : ℕ} (Work : Finset Int) (hn : 0 < n)
    (A B : Fin n → Fin n → ZMod 2) (m : Int → BitVec W) (w : Work → Fin (2 ^ W))
    (hWork : ∀ x : Work, m x.1 = BitVec.ofNat W (w x).1)
    (hRO : ∀ a : Int, isMatMulOutAddr n a = false → a ∉ Work →
      m a = loadWords W ((n : Int) :: IntMatMulProblem.input
        (matZMod2ToInt A, matZMod2ToInt B)) a)
    (a : Int) (ha_ok : isMatMulOutAddr n a = false)
    (cont : BitVec W → InputTree n) :
    (readCellCPS Work hn w a cont).evalLeaf A B = (cont (m a)).evalLeaf A B := by
  unfold readCellCPS
  by_cases hW : a ∈ Work
  · simp only [hW, ↓reduceDIte]
    rw [hWork ⟨a, hW⟩]
  · simp only [hW, ↓reduceDIte]
    have hm_eq := hRO a ha_ok hW
    by_cases hIn : 1 ≤ a ∧ a ≤ ((2 * (n * n) : ℕ) : Int)
    · by_cases hA : (a - 1).toNat < n * n
      · let idx := (a - 1).toNat
        let i : Fin n := ⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr hA⟩
        let k : Fin n := ⟨idx % n, Nat.mod_lt idx hn⟩
        have hdec : decodeInAddr n hn a = some (false, (i, k)) := by
          unfold decodeInAddr
          simp only [hIn, hA, ↓reduceDIte]
          rfl
        rw [hdec]
        dsimp only [InputTree.evalLeaf]
        have ha_idx : a = ((1 + idx : ℕ) : Int) := by dsimp [idx]; omega
        have hmul_eq : i.1 * n + k.1 = idx := by
          change (idx / n) * n + idx % n = idx
          rw [Nat.mul_comm (idx / n) n, Nat.div_add_mod]
        have hma : m a = BitVec.ofInt W (matZMod2ToInt A i k) := by
          rw [hm_eq, ha_idx]
          unfold loadWords IntMatMulProblem
          have hnn : ¬ (((1 + idx : ℕ) : Int) < 0) := by omega
          simp only [hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
          rw [show 1 + idx = idx + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [length_rowByRow_sq]; exact hA),
            ← hmul_eq, getElem?_rowByRow_local]
          rfl
        rw [hma]
        by_cases h0 : A i k = 0 <;> simp [matZMod2ToInt, h0]
      · let idx := (a - 1).toNat
        let idxB := idx - n * n
        have hB : idxB < n * n := by dsimp [idxB, idx]; omega
        let k : Fin n := ⟨idxB / n, (Nat.div_lt_iff_lt_mul hn).mpr hB⟩
        let j : Fin n := ⟨idxB % n, Nat.mod_lt idxB hn⟩
        have hdec : decodeInAddr n hn a = some (true, (k, j)) := by
          unfold decodeInAddr
          simp only [hIn, hA, ↓reduceDIte]
          rfl
        rw [hdec]
        dsimp only [InputTree.evalLeaf]
        have ha_idxB : a = ((1 + n * n + idxB : ℕ) : Int) := by dsimp [idxB, idx]; omega
        have hmul_eq : k.1 * n + j.1 = idxB := by
          change (idxB / n) * n + idxB % n = idxB
          rw [Nat.mul_comm (idxB / n) n, Nat.div_add_mod]
        have hma : m a = BitVec.ofInt W (matZMod2ToInt B k j) := by
          rw [hm_eq, ha_idxB]
          unfold loadWords IntMatMulProblem
          have hnn : ¬ (((1 + n * n + idxB : ℕ) : Int) < 0) := by omega
          simp only [hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
          rw [show 1 + n * n + idxB = (n * n + idxB) + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [length_rowByRow_sq]; omega)]
          have hsub : n * n + idxB - (rowByRow (matZMod2ToInt A)).length = idxB := by
            rw [length_rowByRow_sq]; omega
          rw [hsub, ← hmul_eq, getElem?_rowByRow_local]
          rfl
        rw [hma]
        by_cases h0 : B k j = 0 <;> simp [matZMod2ToInt, h0]
    · have hdec : decodeInAddr n hn a = none := by
        unfold decodeInAddr
        simp only [hIn, ↓reduceDIte]
      rw [hdec]
      dsimp only
      by_cases h0 : a = 0
      · subst h0; simp only [↓reduceIte]; rw [hm_eq]; rfl
      · simp only [h0, ↓reduceIte]
        have hma0 : m a = 0 := by
          rw [hm_eq]
          unfold loadWords IntMatMulProblem
          by_cases hneg : a < 0
          · simp [hneg]
          · simp only [hneg, ↓reduceIte, List.getD_eq_getElem?_getD]
            have hout_f : ¬ (((1 + 2 * (n * n) : ℕ) : Int) ≤ a ∧ a ≤ ((3 * (n * n) : ℕ) : Int)) := by
              unfold isMatMulOutAddr at ha_ok
              simpa using ha_ok
            have hgt : 3 * (n * n) < a.toNat := by omega
            have hlen : ((n : Int) :: (rowByRow (matZMod2ToInt A) ++
                rowByRow (matZMod2ToInt B))).length = 1 + 2 * (n * n) := by
              rw [List.length_cons, List.length_append, length_rowByRow_sq, length_rowByRow_sq]
              ring
            have hnone : ((n : Int) :: (rowByRow (matZMod2ToInt A) ++
                rowByRow (matZMod2ToInt B)))[a.toNat]? = none :=
              List.getElem?_eq_none (by rw [hlen]; omega)
            rw [hnone]; rfl
        rw [hma0]

def runEpochTree {W n : ℕ} (Work : Finset Int) (hn : 0 < n) (P : List StdInstr) :
    (τ pc : ℕ) → (w : Work → Fin (2 ^ W)) →
    (outSet : Finset (Fin n × Fin n)) → (outVal : Fin n × Fin n → ZMod 2) → InputTree n
  | 0, _, _, outSet, outVal => .leaf outSet outVal
  | τ + 1, pc, w, outSet, outVal =>
    let ok (a : Int) : Bool := !isMatMulOutAddr n a
    let commit (dst : Int) (v : BitVec W) : InputTree n :=
      if dst ∈ Work then
        let w' : Work → Fin (2 ^ W) := fun x =>
          if x.1 = dst then ⟨v.toNat, v.isLt⟩ else w x
        runEpochTree Work hn P τ (pc + 1) w' outSet outVal
      else if hout : isMatMulOutAddr n dst = true then
        let ij := decodeOutAddr hn dst hout
        runEpochTree Work hn P τ (pc + 1) w (insert ij outSet)
          (fun pq => if pq = ij then (v.toInt : ZMod 2) else outVal pq)
      else
        .leaf outSet outVal
    let binOp (i j k : Int) (op : BitVec W → BitVec W → BitVec W) : InputTree n :=
      if ok j && ok k then
        readCellCPS Work hn w j fun vj =>
          readCellCPS Work hn w k fun vk =>
            commit i (op vj vk)
      else .leaf outSet outVal
    match P.getD pc .reject with
    | .one i => commit i 1
    | .const i c => commit i (BitVec.ofNat W c)
    | .add i j k => binOp i j k (· + ·)
    | .sub i j k => binOp i j k (· - ·)
    | .mul i j k => binOp i j k (· * ·)
    | .udiv i j k => binOp i j k (fun x y => BitVec.ofNat W (x.toNat / y.toNat))
    | .bitAnd i j k => binOp i j k (· &&& ·)
    | .bitOr i j k => binOp i j k (· ||| ·)
    | .bitXor i j k => binOp i j k (· ^^^ ·)
    | .shl i j k => binOp i j k (fun x y => x <<< y.toNat)
    | .shr i j k => binOp i j k (fun x y => x >>> y.toNat)
    | .load i j =>
        if ok j then
          readCellCPS Work hn w j fun vj =>
            if ok vj.toInt then
              readCellCPS Work hn w vj.toInt fun vtarget =>
                commit i vtarget
            else .leaf outSet outVal
        else .leaf outSet outVal
    | .store i j =>
        if ok i && ok j then
          readCellCPS Work hn w i fun vi =>
            readCellCPS Work hn w j fun vj =>
              commit vi.toInt vj
        else .leaf outSet outVal
    | .bltz i l =>
        if ok i then
          readCellCPS Work hn w i fun vi =>
            runEpochTree Work hn P τ (if vi.toInt < 0 then l else pc + 1) w outSet outVal
        else .leaf outSet outVal
    | .accept | .reject => .leaf outSet outVal

theorem runEpochTree_depth_le {W n : ℕ} (Work : Finset Int) (hn : 0 < n) (P : List StdInstr) :
    ∀ (τ pc : ℕ) (w : Work → Fin (2 ^ W))
      (outSet : Finset (Fin n × Fin n)) (outVal : Fin n × Fin n → ZMod 2),
      (runEpochTree Work hn P τ pc w outSet outVal).depth ≤ 2 * τ
  | 0, _, _, _, _ => by simp [runEpochTree, InputTree.depth]
  | τ + 1, pc, w, outSet, outVal => by
    have hcommit : ∀ (dst : Int) (v : BitVec W),
        (if dst ∈ Work then
          runEpochTree Work hn P τ (pc + 1)
            (fun x => if x.1 = dst then ⟨v.toNat, v.isLt⟩ else w x) outSet outVal
        else if hout : isMatMulOutAddr n dst = true then
          let ij := decodeOutAddr hn dst hout
          runEpochTree Work hn P τ (pc + 1) w (insert ij outSet)
            (fun pq => if pq = ij then (v.toInt : ZMod 2) else outVal pq)
        else .leaf outSet outVal).depth ≤ 2 * τ := by
      intro dst v
      by_cases h1 : dst ∈ Work
      · simp only [h1, ↓reduceIte]; exact runEpochTree_depth_le Work hn P τ _ _ _ _
      · simp only [h1, ↓reduceIte]
        by_cases h2 : isMatMulOutAddr n dst = true
        · simp only [h2, ↓reduceDIte]; exact runEpochTree_depth_le Work hn P τ _ _ _ _
        · simp [h2, InputTree.depth]
    have hbin : ∀ (i j k : Int) (op : BitVec W → BitVec W → BitVec W),
        (if ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) then
          readCellCPS Work hn w j fun vj =>
            readCellCPS Work hn w k fun vk =>
              if i ∈ Work then
                runEpochTree Work hn P τ (pc + 1)
                  (fun x => if x.1 = i then ⟨(op vj vk).toNat, (op vj vk).isLt⟩ else w x)
                  outSet outVal
              else if hout : isMatMulOutAddr n i = true then
                let ij := decodeOutAddr hn i hout
                runEpochTree Work hn P τ (pc + 1) w (insert ij outSet)
                  (fun pq => if pq = ij then ((op vj vk).toInt : ZMod 2) else outVal pq)
              else .leaf outSet outVal
        else .leaf outSet outVal).depth ≤ 2 * (τ + 1) := by
      intro i j k op
      by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
      · simp only [hok, ↓reduceIte]
        have hstep1 := readCellCPS_depth_le (d := 2 * τ + 1) Work hn w j _ fun vj =>
          readCellCPS_depth_le (d := 2 * τ) Work hn w k _ fun vk => hcommit i (op vj vk)
        omega
      · simp only [eq_false hok, ↓reduceIte, InputTree.depth]
        omega
    unfold runEpochTree
    cases hpc : P.getD pc .reject with
    | one i => exact (hcommit i 1).trans (by omega)
    | const i c => exact (hcommit i (BitVec.ofNat W c)).trans (by omega)
    | add i j k => exact hbin i j k (· + ·)
    | sub i j k => exact hbin i j k (· - ·)
    | mul i j k => exact hbin i j k (· * ·)
    | udiv i j k => exact hbin i j k _
    | bitAnd i j k => exact hbin i j k (· &&& ·)
    | bitOr i j k => exact hbin i j k (· ||| ·)
    | bitXor i j k => exact hbin i j k (· ^^^ ·)
    | shl i j k => exact hbin i j k _
    | shr i j k => exact hbin i j k _
    | load i j =>
      dsimp only
      by_cases hok1 : (!isMatMulOutAddr n j) = true
      · simp only [hok1, ↓reduceIte]
        have hcont : ∀ vj : BitVec W,
            (if (!isMatMulOutAddr n vj.toInt) = true then
              readCellCPS Work hn w vj.toInt fun vtarget =>
                if i ∈ Work then
                  runEpochTree Work hn P τ (pc + 1)
                    (fun x => if x.1 = i then ⟨vtarget.toNat, vtarget.isLt⟩ else w x)
                    outSet outVal
                else if hout : isMatMulOutAddr n i = true then
                  let ij := decodeOutAddr hn i hout
                  runEpochTree Work hn P τ (pc + 1) w (insert ij outSet)
                    (fun pq => if pq = ij then (vtarget.toInt : ZMod 2) else outVal pq)
                else .leaf outSet outVal
             else .leaf outSet outVal).depth ≤ 2 * τ + 1 := by
          intro vj
          by_cases hok2 : (!isMatMulOutAddr n vj.toInt) = true
          · simp only [hok2, ↓reduceIte]
            exact readCellCPS_depth_le (d := 2 * τ) Work hn w vj.toInt _ fun vt => hcommit i vt
          · simp only [eq_false hok2, ↓reduceIte, InputTree.depth]
            omega
        have hstep1 := readCellCPS_depth_le (d := 2 * τ + 1) Work hn w j _ hcont
        omega
      · simp only [eq_false hok1, ↓reduceIte, InputTree.depth]
        omega
    | store i j =>
      dsimp only
      by_cases hok : ((!isMatMulOutAddr n i) && (!isMatMulOutAddr n j)) = true
      · simp only [hok, ↓reduceIte]
        have hstep1 := readCellCPS_depth_le (d := 2 * τ + 1) Work hn w i _ fun vi =>
          readCellCPS_depth_le (d := 2 * τ) Work hn w j _ fun vj => hcommit vi.toInt vj
        omega
      · simp only [eq_false hok, ↓reduceIte, InputTree.depth]
        omega
    | bltz i l =>
      dsimp only
      by_cases hok : (!isMatMulOutAddr n i) = true
      · simp only [hok, ↓reduceIte]
        have hstep1 := readCellCPS_depth_le (d := 2 * τ) Work hn w i _ fun vi =>
          runEpochTree_depth_le Work hn P τ (if vi.toInt < 0 then l else pc + 1) w outSet outVal
        omega
      · simp only [eq_false hok, ↓reduceIte, InputTree.depth]
        omega
    | accept => simp [InputTree.depth]
    | reject => simp [InputTree.depth]

private lemma execStdWorkspaceFull_epoch_step
    {W n : ℕ} (Work : Finset Int) (hn : 0 < n)
    (hDisj : ∀ a ∈ Work, isMatMulInAddr n a = false ∧ isMatMulOutAddr n a = false)
    (P : List StdInstr) (A B : Fin n → Fin n → ZMod 2)
    (m_f : Int → BitVec W) (written_f : Finset Int)
    (written₀ : Finset Int) :
    ∀ (τ t_rem pc : ℕ) (m : Int → BitVec W) (written : Finset Int)
      (outSet : Finset (Fin n × Fin n)) (outVal : Fin n × Fin n → ZMod 2),
      execStdWorkspaceFull Work n P t_rem pc m written = some (true, m_f, written_f) →
      (∀ a ∈ written, isMatMulOutAddr n a = true) →
      (∀ a : Int, isMatMulOutAddr n a = false → a ∉ Work →
        m a = loadWords W ((n : Int) :: IntMatMulProblem.input
          (matZMod2ToInt A, matZMod2ToInt B)) a) →
      written₀ ⊆ written →
      (∀ a ∈ written \ written₀,
        ∃ ha : isMatMulOutAddr n a = true, decodeOutAddr hn a ha ∈ outSet) →
      (∀ ij ∈ outSet,
        (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int)) ∈ written ∧
        outVal ij =
          ((m_f (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int))).toInt : ZMod 2)) →
      let w : Work → Fin (2 ^ W) := fun x => ⟨(m x.1).toNat, (m x.1).isLt⟩
      let L := (runEpochTree Work hn P τ pc w outSet outVal).evalLeaf A B
      (∀ ij ∈ L.1,
        ((m_f (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int))).toInt : ZMod 2) =
          L.2 ij) ∧
      ∃ (t_next pc_next : ℕ) (m_next : Int → BitVec W) (written_next : Finset Int),
        execStdWorkspaceFull Work n P t_next pc_next m_next written_next =
          some (true, m_f, written_f) ∧
        (t_next + τ ≤ t_rem ∨ written_next = written_f) ∧
        (∀ a ∈ written_next, isMatMulOutAddr n a = true) ∧
        (∀ a : Int, isMatMulOutAddr n a = false → a ∉ Work →
          m_next a = loadWords W ((n : Int) :: IntMatMulProblem.input
            (matZMod2ToInt A, matZMod2ToInt B)) a) ∧
        (written_next \ written₀).card ≤ L.1.card
  | 0, t_rem, pc, m, written, outSet, outVal, hex, hWOut, hRO, _, hCov, hInv => by
    dsimp only [runEpochTree, InputTree.evalLeaf]
    refine ⟨fun ij hij => (hInv ij hij).2.symm,
      t_rem, pc, m, written, hex, Or.inl (by omega), hWOut, hRO, ?_⟩
    refine Finset.card_le_card_of_injOn
      (fun a => if ha : isMatMulOutAddr n a = true then decodeOutAddr hn a ha else (⟨0, hn⟩, ⟨0, hn⟩))
      (fun a ha => by
        rw [Finset.mem_coe] at ha ⊢
        rcases hCov a ha with ⟨haOut, hmem⟩
        simpa [haOut] using hmem)
      (fun a₁ ha₁ a₂ ha₂ hEq => by
        rw [Finset.mem_coe] at ha₁ ha₂
        rcases hCov a₁ ha₁ with ⟨hO₁, _⟩
        rcases hCov a₂ ha₂ with ⟨hO₂, _⟩
        simp only [hO₁, hO₂, ↓reduceDIte] at hEq
        have he₁ := decodeOutAddr_encode hn a₁ hO₁
        have he₂ := decodeOutAddr_encode hn a₂ hO₂
        dsimp only at he₁ he₂
        rw [← he₁, ← he₂, hEq])
  | τ + 1, t_rem, pc, m, written, outSet, outVal, hex, hWOut, hRO, hSub0, hCov, hInv => by
    rcases t_rem with _ | t'
    · simp [execStdWorkspaceFull] at hex
    let w : Work → Fin (2 ^ W) := fun x => ⟨(m x.1).toNat, (m x.1).isLt⟩
    have hWork : ∀ x : Work, m x.1 = BitVec.ofNat W (w x).1 := fun x =>
      BitVec.eq_of_toNat_eq (by simp [w])
    have hCommitStep : ∀ (dst : Int) (v : BitVec W)
        {pc₁ : ℕ} {m₁ : Int → BitVec W} {written₁ : Finset Int},
        writeStdWorkspace Work n pc m written dst v = some (pc₁, m₁, written₁) →
        execStdWorkspaceFull Work n P t' pc₁ m₁ written₁ = some (true, m_f, written_f) →
        let L := (if dst ∈ Work then
            runEpochTree Work hn P τ (pc + 1)
              (fun x => if x.1 = dst then ⟨v.toNat, v.isLt⟩ else w x) outSet outVal
          else if hout : isMatMulOutAddr n dst = true then
            let ij := decodeOutAddr hn dst hout
            runEpochTree Work hn P τ (pc + 1) w (insert ij outSet)
              (fun pq => if pq = ij then (v.toInt : ZMod 2) else outVal pq)
          else .leaf outSet outVal).evalLeaf A B
        (∀ ij ∈ L.1,
          ((m_f (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int))).toInt : ZMod 2) =
            L.2 ij) ∧
        ∃ (t_next pc_next : ℕ) (m_next : Int → BitVec W) (written_next : Finset Int),
          execStdWorkspaceFull Work n P t_next pc_next m_next written_next =
            some (true, m_f, written_f) ∧
          (t_next + (τ + 1) ≤ t' + 1 ∨ written_next = written_f) ∧
          (∀ a ∈ written_next, isMatMulOutAddr n a = true) ∧
          (∀ a : Int, isMatMulOutAddr n a = false → a ∉ Work →
            m_next a = loadWords W ((n : Int) :: IntMatMulProblem.input
              (matZMod2ToInt A, matZMod2ToInt B)) a) ∧
          (written_next \ written₀).card ≤ L.1.card := by
      intro dst v pc₁ m₁ written₁ hwr hex₁
      rcases writeStdWorkspace_props Work pc m written dst v hwr with
        ⟨hpc₁, hm₁, _, hRO₁, hcase⟩
      rw [hpc₁, hm₁] at hex₁
      have hRO' : ∀ a : Int, isMatMulOutAddr n a = false → a ∉ Work →
          (if a = dst then v else m a) =
            loadWords W ((n : Int) :: IntMatMulProblem.input
              (matZMod2ToInt A, matZMod2ToInt B)) a :=
        fun a ha1 ha2 => (hm₁ ▸ hRO₁ a ha1 ha2).trans (hRO a ha1 ha2)
      rcases hcase with ⟨hdstW, hw_eq1⟩ | ⟨hdstNW, hdstOut, hdstNotW, hw_eq1⟩
      · rw [hw_eq1] at hex₁
        have hw_eq : (fun x : Work => if x.1 = dst then (⟨v.toNat, v.isLt⟩ : Fin (2 ^ W)) else w x) =
            (fun x : Work => ⟨((if x.1 = dst then v else m x.1)).toNat,
              ((if x.1 = dst then v else m x.1)).isLt⟩) := by
          ext x
          by_cases hx : x.1 = dst <;> simp [hx, w]
        dsimp only
        simp only [hdstW, ↓reduceIte, hw_eq]
        rcases execStdWorkspaceFull_epoch_step Work hn hDisj P A B m_f written_f written₀
          τ t' (pc + 1) (fun x => if x = dst then v else m x) written outSet outVal
          hex₁ hWOut hRO' hSub0 hCov hInv with
          ⟨hL1, t_next, pc_next, m_next, written_next, h1, h2, h3, h4, h5⟩
        refine ⟨hL1, t_next, pc_next, m_next, written_next, h1, ?_, h3, h4, h5⟩
        rcases h2 with hle | heq
        · exact Or.inl (by omega)
        · exact Or.inr heq
      · rw [hw_eq1] at hex₁
        let w_upd : Work → Fin (2 ^ W) :=
          fun x => ⟨((if x.1 = dst then v else m x.1)).toNat,
            ((if x.1 = dst then v else m x.1)).isLt⟩
        have hw_eq : w = w_upd := by
          ext x
          have hne : x.1 ≠ dst := fun h => hdstNW (h ▸ x.2)
          simp [hne, w, w_upd]
        let ij_new := decodeOutAddr hn dst hdstOut
        have hWOut₁ : ∀ a ∈ insert dst written, isMatMulOutAddr n a = true := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact hdstOut
          · exact hWOut a ha'
        have hmf_dst : m_f dst = v := by
          have hpres := (execStdWorkspaceFull_preserves_written Work hDisj P t' (pc + 1)
            (fun x => if x = dst then v else m x) (insert dst written) hex₁ hWOut₁).2.2.1
            dst (Finset.mem_insert_self _ _)
          simpa using hpres
        have hij_not_out : ij_new ∉ outSet := by
          intro hmem
          have hinW := (hInv ij_new hmem).1
          have henc := decodeOutAddr_encode hn dst hdstOut
          dsimp only [ij_new] at hinW
          rw [henc] at hinW
          exact hdstNotW hinW
        have hCov₁ : ∀ a ∈ insert dst written \ written₀,
            ∃ ha : isMatMulOutAddr n a = true, decodeOutAddr hn a ha ∈ insert ij_new outSet := by
          intro a ha
          rcases Finset.mem_sdiff.mp ha with ⟨haIns, haNot0⟩
          rcases Finset.mem_insert.mp haIns with rfl | haW
          · exact ⟨hdstOut, Finset.mem_insert_self _ _⟩
          · rcases hCov a (Finset.mem_sdiff.mpr ⟨haW, haNot0⟩) with ⟨haO, hmO⟩
            exact ⟨haO, Finset.mem_insert_of_mem hmO⟩
        have hInv₁ : ∀ ij ∈ insert ij_new outSet,
            (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int)) ∈ insert dst written ∧
            (if ij = ij_new then (v.toInt : ZMod 2) else outVal ij) =
              ((m_f (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int))).toInt : ZMod 2) := by
          intro ij hij
          rcases Finset.mem_insert.mp hij with rfl | hij'
          · simp only [↓reduceIte]
            have henc := decodeOutAddr_encode hn dst hdstOut
            dsimp only [ij_new]
            rw [henc, hmf_dst]
            exact ⟨Finset.mem_insert_self _ _, rfl⟩
          · have hne : ij ≠ ij_new := fun h => hij_not_out (h ▸ hij')
            simp only [hne, ↓reduceIte]
            rcases hInv ij hij' with ⟨h1, h2⟩
            exact ⟨Finset.mem_insert_of_mem h1, h2⟩
        rcases execStdWorkspaceFull_epoch_step Work hn hDisj P A B m_f written_f written₀
          τ t' (pc + 1) (fun x => if x = dst then v else m x) (insert dst written)
          (insert ij_new outSet) (fun pq => if pq = ij_new then (v.toInt : ZMod 2) else outVal pq)
          hex₁ hWOut₁ hRO' (hSub0.trans (Finset.subset_insert _ _)) hCov₁ hInv₁ with
          ⟨hL1, t_next, pc_next, m_next, written_next, h1, h2, h3, h4, h5⟩
        dsimp only
        simp only [hdstNW, ↓reduceIte, hdstOut, ↓reduceDIte]
        rw [hw_eq]
        refine ⟨hL1, t_next, pc_next, m_next, written_next, h1, ?_, h3, h4, h5⟩
        rcases h2 with hle | heq
        · exact Or.inl (by omega)
        · exact Or.inr heq
    have hBinStep : ∀ (i j k : Int) (op : BitVec W → BitVec W → BitVec W),
        (match (if ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) then
            writeStdWorkspace Work n pc m written i (op (m j) (m k))
          else none) with
         | some (pc', m', written') => execStdWorkspaceFull Work n P t' pc' m' written'
         | none => none) = some (true, m_f, written_f) →
        let L := (if ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) then
            readCellCPS Work hn w j fun vj =>
              readCellCPS Work hn w k fun vk =>
                if i ∈ Work then
                  runEpochTree Work hn P τ (pc + 1)
                    (fun x => if x.1 = i then ⟨(op vj vk).toNat, (op vj vk).isLt⟩ else w x)
                    outSet outVal
                else if hout : isMatMulOutAddr n i = true then
                  let ij := decodeOutAddr hn i hout
                  runEpochTree Work hn P τ (pc + 1) w (insert ij outSet)
                    (fun pq => if pq = ij then ((op vj vk).toInt : ZMod 2) else outVal pq)
                else .leaf outSet outVal
          else .leaf outSet outVal).evalLeaf A B
        (∀ ij ∈ L.1,
          ((m_f (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int))).toInt : ZMod 2) =
            L.2 ij) ∧
        ∃ (t_next pc_next : ℕ) (m_next : Int → BitVec W) (written_next : Finset Int),
          execStdWorkspaceFull Work n P t_next pc_next m_next written_next =
            some (true, m_f, written_f) ∧
          (t_next + (τ + 1) ≤ t' + 1 ∨ written_next = written_f) ∧
          (∀ a ∈ written_next, isMatMulOutAddr n a = true) ∧
          (∀ a : Int, isMatMulOutAddr n a = false → a ∉ Work →
            m_next a = loadWords W ((n : Int) :: IntMatMulProblem.input
              (matZMod2ToInt A, matZMod2ToInt B)) a) ∧
          (written_next \ written₀).card ≤ L.1.card := by
      intro i j k op hexMatch
      by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
      · simp only [hok, ↓reduceIte] at hexMatch ⊢
        rcases Bool.and_eq_true_iff.mp hok with ⟨hok_j, hok_k⟩
        have hj_f : isMatMulOutAddr n j = false := by simpa using hok_j
        have hk_f : isMatMulOutAddr n k = false := by simpa using hok_k
        cases hwr : writeStdWorkspace Work n pc m written i (op (m j) (m k)) with
        | none => rw [hwr] at hexMatch; cases hexMatch
        | some st =>
          rw [hwr] at hexMatch
          rcases st with ⟨pc₁, m₁, written₁⟩
          rw [readCellCPS_evalLeaf Work hn A B m w hWork hRO j hj_f,
            readCellCPS_evalLeaf Work hn A B m w hWork hRO k hk_f]
          exact hCommitStep i (op (m j) (m k)) hwr hexMatch
      · simp only [eq_false hok, ↓reduceIte] at hexMatch; cases hexMatch
    unfold execStdWorkspaceFull stepStdWorkspace at hex
    dsimp only at hex
    unfold runEpochTree
    cases hpc : P.getD pc .reject with
    | one i =>
      rw [hpc] at hex; dsimp only at hex
      cases hwr : writeStdWorkspace Work n pc m written i 1 with
      | none => rw [hwr] at hex; cases hex
      | some st =>
        rw [hwr] at hex
        rcases st with ⟨pc₁, m₁, written₁⟩
        exact hCommitStep i 1 hwr hex
    | const i c =>
      rw [hpc] at hex; dsimp only at hex
      cases hwr : writeStdWorkspace Work n pc m written i (BitVec.ofNat W c) with
      | none => rw [hwr] at hex; cases hex
      | some st =>
        rw [hwr] at hex
        rcases st with ⟨pc₁, m₁, written₁⟩
        exact hCommitStep i (BitVec.ofNat W c) hwr hex
    | add i j k => rw [hpc] at hex; dsimp only at hex; exact hBinStep i j k (· + ·) hex
    | sub i j k => rw [hpc] at hex; dsimp only at hex; exact hBinStep i j k (· - ·) hex
    | mul i j k => rw [hpc] at hex; dsimp only at hex; exact hBinStep i j k (· * ·) hex
    | udiv i j k => rw [hpc] at hex; dsimp only at hex; exact hBinStep i j k _ hex
    | bitAnd i j k => rw [hpc] at hex; dsimp only at hex; exact hBinStep i j k (· &&& ·) hex
    | bitOr i j k => rw [hpc] at hex; dsimp only at hex; exact hBinStep i j k (· ||| ·) hex
    | bitXor i j k => rw [hpc] at hex; dsimp only at hex; exact hBinStep i j k (· ^^^ ·) hex
    | shl i j k => rw [hpc] at hex; dsimp only at hex; exact hBinStep i j k _ hex
    | shr i j k => rw [hpc] at hex; dsimp only at hex; exact hBinStep i j k _ hex
    | load i_reg j_reg =>
      rw [hpc] at hex; dsimp only at hex ⊢
      by_cases hok1 : (!isMatMulOutAddr n j_reg) = true
      · have hj_f : isMatMulOutAddr n j_reg = false := by simpa using hok1
        simp only [hok1, Bool.true_and, ↓reduceIte] at hex ⊢
        by_cases hok2 : (!isMatMulOutAddr n (m j_reg).toInt) = true
        · have hmj_f : isMatMulOutAddr n (m j_reg).toInt = false := by simpa using hok2
          simp only [hok2, ↓reduceIte] at hex
          cases hwr : writeStdWorkspace Work n pc m written i_reg (m (m j_reg).toInt) with
          | none => rw [hwr] at hex; cases hex
          | some st =>
            rw [hwr] at hex
            rcases st with ⟨pc₁, m₁, written₁⟩
            rw [readCellCPS_evalLeaf Work hn A B m w hWork hRO j_reg hj_f]
            simp only [hok2, ↓reduceIte]
            rw [readCellCPS_evalLeaf Work hn A B m w hWork hRO (m j_reg).toInt hmj_f]
            exact hCommitStep i_reg (m (m j_reg).toInt) hwr hex
        · simp only [eq_false hok2, ↓reduceIte] at hex; cases hex
      · have hf1 : (!isMatMulOutAddr n j_reg) = false := Bool.eq_false_iff.mpr hok1
        simp only [hf1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hex; cases hex
    | store i_reg j_reg =>
      rw [hpc] at hex; dsimp only at hex ⊢
      by_cases hok : ((!isMatMulOutAddr n i_reg) && (!isMatMulOutAddr n j_reg)) = true
      · simp only [hok, ↓reduceIte] at hex ⊢
        rcases Bool.and_eq_true_iff.mp hok with ⟨hok1, hok2⟩
        have hi_f : isMatMulOutAddr n i_reg = false := by simpa using hok1
        have hj_f : isMatMulOutAddr n j_reg = false := by simpa using hok2
        cases hwr : writeStdWorkspace Work n pc m written (m i_reg).toInt (m j_reg) with
        | none => rw [hwr] at hex; cases hex
        | some st =>
          rw [hwr] at hex
          rcases st with ⟨pc₁, m₁, written₁⟩
          rw [readCellCPS_evalLeaf Work hn A B m w hWork hRO i_reg hi_f,
            readCellCPS_evalLeaf Work hn A B m w hWork hRO j_reg hj_f]
          exact hCommitStep (m i_reg).toInt (m j_reg) hwr hex
      · simp only [eq_false hok, ↓reduceIte] at hex; cases hex
    | bltz i_reg l_tgt =>
      rw [hpc] at hex; dsimp only at hex ⊢
      by_cases hok : (!isMatMulOutAddr n i_reg) = true
      · have hi_f : isMatMulOutAddr n i_reg = false := by simpa using hok
        simp only [hok, ↓reduceIte] at hex ⊢
        rw [readCellCPS_evalLeaf Work hn A B m w hWork hRO i_reg hi_f]
        rcases execStdWorkspaceFull_epoch_step Work hn hDisj P A B m_f written_f written₀
          τ t' (if (m i_reg).toInt < 0 then l_tgt else pc + 1) m written outSet outVal
          hex hWOut hRO hSub0 hCov hInv with
          ⟨hL1, t_next, pc_next, m_next, written_next, h1, h2, h3, h4, h5⟩
        refine ⟨hL1, t_next, pc_next, m_next, written_next, h1, ?_, h3, h4, h5⟩
        rcases h2 with hle | heq
        · exact Or.inl (by omega)
        · exact Or.inr heq
      · simp only [eq_false hok, ↓reduceIte] at hex; cases hex
    | accept =>
      rw [hpc] at hex
      injection hex with hex'
      rcases Prod.mk.inj hex' with ⟨_, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      dsimp only [InputTree.evalLeaf]
      refine ⟨fun ij hij => (hInv ij hij).2.symm,
        t' + 1, pc, m, written, by unfold execStdWorkspaceFull; rw [hpc],
        Or.inr rfl, hWOut, hRO, ?_⟩
      refine Finset.card_le_card_of_injOn
        (fun a => if ha : isMatMulOutAddr n a = true then decodeOutAddr hn a ha else (⟨0, hn⟩, ⟨0, hn⟩))
        (fun a ha => by
          rw [Finset.mem_coe] at ha ⊢
          rcases hCov a ha with ⟨haOut, hmem⟩
          simpa [haOut] using hmem)
        (fun a₁ ha₁ a₂ ha₂ hEq => by
          rw [Finset.mem_coe] at ha₁ ha₂
          rcases hCov a₁ ha₁ with ⟨hO₁, _⟩
          rcases hCov a₂ ha₂ with ⟨hO₂, _⟩
          simp only [hO₁, hO₂, ↓reduceDIte] at hEq
          have he₁ := decodeOutAddr_encode hn a₁ hO₁
          have he₂ := decodeOutAddr_encode hn a₂ hO₂
          dsimp only at he₁ he₂
          rw [← he₁, ← he₂, hEq])
    | reject =>
      rw [hpc] at hex
      injection hex with hex'
      exact Bool.noConfusion (Prod.mk.inj hex').1

/-! ### Multi-Epoch Iteration, Master `T² · S = Ω(n⁶)` Theorem, and Short-Word Separations -/

private lemma execStdWorkspaceFull_multi_epoch
    {W n : ℕ} (Work : Finset Int) (hn : 0 < n)
    (hDisj : ∀ a ∈ Work, isMatMulInAddr n a = false ∧ isMatMulOutAddr n a = false)
    (P : List StdInstr) (A B : Fin n → Fin n → ZMod 2)
    (m_f : Int → BitVec W) (written_f : Finset Int)
    (hout_f : ∀ ij : Fin n × Fin n,
      ((m_f (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int))).toInt : ZMod 2) =
        ∑ u : Fin n, A ij.1 u * B u ij.2)
    {τ k : ℕ} (hk_pos : 1 ≤ k) :
    ∀ (E t_rem pc : ℕ) (m : Int → BitVec W) (written : Finset Int),
      t_rem < E * τ →
      execStdWorkspaceFull Work n P t_rem pc m written = some (true, m_f, written_f) →
      (∀ a ∈ written, isMatMulOutAddr n a = true) →
      (∀ a : Int, isMatMulOutAddr n a = false → a ∉ Work →
        m a = loadWords W ((n : Int) :: IntMatMulProblem.input
          (matZMod2ToInt A, matZMod2ToInt B)) a) →
      (written_f \ written).card ≤ E * (k - 1) ∨
      ∃ σ : Fin (P.length + 1) × (Work → Fin (2 ^ W)),
        let L := (runEpochTree Work hn P τ σ.1.1 σ.2 ∅ (fun _ => 0)).evalLeaf A B
        k ≤ L.1.card ∧
        ∀ ij ∈ L.1, (∑ u : Fin n, A ij.1 u * B u ij.2) = L.2 ij
  | 0, t_rem, _, _, _, hlt, _, _, _ => by simp at hlt
  | E + 1, t_rem, pc, m, written, hlt, hex, hWOut, hRO => by
    have hpc_lt : pc < P.length := pc_lt_of_execStdWorkspaceFull_true Work P hex
    let w : Work → Fin (2 ^ W) := fun x => ⟨(m x.1).toNat, (m x.1).isLt⟩
    let σ₀ : Fin (P.length + 1) × (Work → Fin (2 ^ W)) :=
      (⟨pc, Nat.lt_succ_of_lt hpc_lt⟩, w)
    rcases execStdWorkspaceFull_epoch_step Work hn hDisj P A B m_f written_f written
      τ t_rem pc m written ∅ (fun _ => 0) hex hWOut hRO (Finset.Subset.refl _)
      (fun a ha => by simp at ha) (fun ij hij => by simp at hij) with
      ⟨hL_val, t_next, pc_next, m_next, written_next, hex_next, hprog, hWOut_next, hRO_next, hcard_L⟩
    let L := (runEpochTree Work hn P τ σ₀.1.1 σ₀.2 ∅ (fun _ => 0)).evalLeaf A B
    by_cases hHeavy : k ≤ L.1.card
    · refine Or.inr ⟨σ₀, hHeavy, fun ij hij => ?_⟩
      rw [← hout_f ij]
      exact hL_val ij hij
    · have hstep_le : (written_next \ written).card ≤ k - 1 := by
        have : L.1.card ≤ k - 1 := by omega
        exact hcard_L.trans this
      rcases hprog with ht_le | hdone
      · have ht_lt_E : t_next < E * τ := by
          rw [Nat.succ_mul] at hlt; omega
        rcases execStdWorkspaceFull_multi_epoch Work hn hDisj P A B m_f written_f hout_f hk_pos
          E t_next pc_next m_next written_next ht_lt_E hex_next hWOut_next hRO_next with
          hrem | hhit
        · apply Or.inl
          have hsdiff_sub : written_f \ written ⊆
              (written_next \ written) ∪ (written_f \ written_next) := by
            refine Finset.subset_iff.mpr fun a ha => ?_
            rcases Finset.mem_sdiff.mp ha with ⟨haF, haNotW⟩
            by_cases haN : a ∈ written_next
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haN, haNotW⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨haF, haN⟩)
          calc
            (written_f \ written).card
              ≤ ((written_next \ written) ∪ (written_f \ written_next)).card :=
                Finset.card_le_card hsdiff_sub
            _ ≤ (written_next \ written).card + (written_f \ written_next).card :=
                Finset.card_union_le _ _
            _ ≤ (k - 1) + E * (k - 1) := Nat.add_le_add hstep_le hrem
            _ = (E + 1) * (k - 1) := by ring
        · exact Or.inr hhit
      · apply Or.inl
        rw [← hdone]
        calc
          (written_next \ written).card ≤ k - 1 := hstep_le
          _ = 1 * (k - 1) := (one_mul _).symm
          _ ≤ (E + 1) * (k - 1) := Nat.mul_le_mul_right _ (by omega)

private lemma f2ProdNonzeroCount_le_written_card {W n : ℕ} (Work : Finset Int)
    (hDisj : ∀ a ∈ Work, isMatMulInAddr n a = false ∧ isMatMulOutAddr n a = false)
    (P : List StdInstr) (A B : Fin n → Fin n → ZMod 2)
    {t : ℕ} {m_f : Int → BitVec W} {written_f : Finset Int}
    (hex : execStdWorkspaceFull Work n P t 0
      (loadWords W ((n : Int) :: IntMatMulProblem.input
        (matZMod2ToInt A, matZMod2ToInt B))) ∅ = some (true, m_f, written_f))
    (hout : IntMatMulProblem.output (matZMod2ToInt A, matZMod2ToInt B)
      (fun a => (m_f ((1 + (IntMatMulProblem.input
        (matZMod2ToInt A, matZMod2ToInt B)).length + a : ℕ) : Int)).toInt)) :
    f2ProdNonzeroCount A B ≤ written_f.card := by
  have hunmod := (execStdWorkspaceFull_preserves_written Work hDisj P t 0 _ ∅ hex
    (fun _ h => (Finset.notMem_empty _ h).elim)).2.2.2
  refine Finset.card_le_card_of_injOn
    (fun ij : Fin n × Fin n => (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int)))
    (fun ij hij => by
      rw [Finset.mem_coe] at hij ⊢
      have hnz : (∑ k : Fin n, A ij.1 k * B k ij.2) ≠ 0 := (Finset.mem_filter.mp hij).2
      have hij_lt : ij.1.1 * n + ij.2.1 < n * n := by
        calc
          ij.1.1 * n + ij.2.1 < ij.1.1 * n + n := Nat.add_lt_add_left ij.2.2 _
          _ = (ij.1.1 + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n ij.1.2
      let addr : Int := (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int))
      have haOut : isMatMulOutAddr n addr = true := by
        unfold isMatMulOutAddr; dsimp [addr]; simp; omega
      by_contra hnotF
      have hmf_eq := hunmod addr haOut hnotF
      have hm₀_zero : loadWords W ((n : Int) :: IntMatMulProblem.input
          (matZMod2ToInt A, matZMod2ToInt B)) addr = 0 := by
        unfold loadWords IntMatMulProblem
        have hnn : ¬ (addr < 0) := by dsimp [addr]; omega
        simp only [hnn, ↓reduceIte, List.getD_eq_getElem?_getD]
        have hlen : ((n : Int) :: (rowByRow (matZMod2ToInt A) ++
            rowByRow (matZMod2ToInt B))).length = 1 + 2 * (n * n) := by
          rw [List.length_cons, List.length_append, length_rowByRow_sq, length_rowByRow_sq]; ring
        have hnone : ((n : Int) :: (rowByRow (matZMod2ToInt A) ++
            rowByRow (matZMod2ToInt B)))[addr.toNat]? = none :=
          List.getElem?_eq_none (by rw [hlen]; dsimp [addr]; omega)
        rw [hnone]; rfl
      have hmf0 : m_f addr = 0 := hmf_eq.trans hm₀_zero
      have hout_ij :
          (m_f (((1 + (IntMatMulProblem.input (matZMod2ToInt A, matZMod2ToInt B)).length +
            (ij.1.1 * n + ij.2.1) : ℕ) : Int))).toInt =
            ∑ k : Fin n, matZMod2ToInt A ij.1 k * matZMod2ToInt B k ij.2 := hout ij.1 ij.2
      have hin_len : (IntMatMulProblem.input (matZMod2ToInt A, matZMod2ToInt B)).length =
          2 * (n * n) := by
        dsimp [IntMatMulProblem]
        rw [List.length_append, length_rowByRow_sq, length_rowByRow_sq, two_mul]
      rw [hin_len] at hout_ij
      change (m_f addr).toInt = _ at hout_ij
      rw [hmf0] at hout_ij
      have h0_toInt : (0 : BitVec W).toInt = 0 := by simp
      rw [h0_toInt] at hout_ij
      have hcast : ((0 : Int) : ZMod 2) =
          ((∑ k : Fin n, matZMod2ToInt A ij.1 k * matZMod2ToInt B k ij.2 : Int) : ZMod 2) :=
        congrArg (Int.cast (R := ZMod 2)) hout_ij
      have hmat_cast : ∀ x : ZMod 2, ((if x = 0 then (0 : Int) else 1 : Int) : ZMod 2) = x := by
        intro x; fin_cases x <;> rfl
      push_cast at hcast
      have hsum_eq :
          (∑ k : Fin n, (matZMod2ToInt A ij.1 k : ZMod 2) * (matZMod2ToInt B k ij.2 : ZMod 2)) =
            ∑ k : Fin n, A ij.1 k * B k ij.2 :=
        Finset.sum_congr rfl fun k _ => by
          dsimp [matZMod2ToInt]; rw [hmat_cast, hmat_cast]
      rw [hsum_eq] at hcast
      exact hnz hcast.symm)
    (fun p₁ _ p₂ _ hEq => by
      have hn_pos : 0 < n := p₁.1.pos
      have hnat : p₁.1.1 * n + p₁.2.1 = p₂.1.1 * n + p₂.2.1 :=
        Nat.add_left_cancel (Int.ofNat.inj hEq)
      have h1 : p₁.1.1 = p₂.1.1 := by
        have hd1 : (p₁.1.1 * n + p₁.2.1) / n = p₁.1.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_zero_iff.mpr (Or.inr p₁.2.2),
            add_zero]
        have hd2 : (p₂.1.1 * n + p₂.2.1) / n = p₂.1.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_zero_iff.mpr (Or.inr p₂.2.2),
            add_zero]
        rw [← hd1, hnat, hd2]
      have h2 : p₁.2.1 = p₂.2.1 := by rw [h1] at hnat; omega
      exact Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- Opaque-variable algebraic combination of epoch counts `E`, query width `s`, and epoch length
`τ`, avoiding `whnf` unfolding of `Nat.log2` and `Nat.sqrt` inside degree-6 polynomials. -/
private lemma epoch_arith_combine {n t r E s τ g : ℕ}
    (hr_ge4 : 4 ≤ r) (hs_ge13 : 13 ≤ s) (hg_ge2 : 2 ≤ g) (hτ_pos : 1 ≤ τ)
    (ht_ge_sq : n ^ 2 ≤ t)
    (hE_def : E = t / τ + 1)
    (hn_lt_16 : n < 16 * (g + 1))
    (h2τ : (g + 1) * s ≤ 2 * τ + 1)
    (hs_upper : 48 * r < (s + 1) ^ 2)
    (hn2_le : n ^ 2 ≤ 384 * E * r) :
    n ^ 6 ≤ 18939904 * t ^ 2 * r := by
  by_cases ht_lt_τ : t < τ
  · have hE1 : E = 1 := by
      rw [hE_def, Nat.div_eq_zero_iff.mpr (Or.inr ht_lt_τ)]
    rw [hE1] at hn2_le
    have hn4 : (n ^ 2) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht_ge_sq 2
    calc
      n ^ 6 = (n ^ 2) ^ 2 * n ^ 2 := by ring
      _ ≤ t ^ 2 * (384 * 1 * r) := Nat.mul_le_mul hn4 hn2_le
      _ ≤ 18939904 * t ^ 2 * r := by nlinarith
  · have hτ_le_t : τ ≤ t := by omega
    have hEτ_le_2t : E * τ ≤ 2 * t := by
      have hdiv_pos : 1 ≤ t / τ := (Nat.le_div_iff_mul_le hτ_pos).mpr (by omega)
      have hE_le : E ≤ 2 * (t / τ) := by rw [hE_def]; omega
      calc
        E * τ ≤ (2 * (t / τ)) * τ := Nat.mul_le_mul_right τ hE_le
        _ = 2 * ((t / τ) * τ) := by ring
        _ ≤ 2 * t := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self t τ)
    have hns_le_34τ : n * s ≤ 34 * τ := by
      have hgs_ge : 39 ≤ (g + 1) * s := by nlinarith
      nlinarith
    have h36r_le_s2 : 36 * r ≤ s ^ 2 := by nlinarith
    have hsq1 : (n ^ 2) ^ 2 ≤ (384 * E * r) ^ 2 := Nat.pow_le_pow_left hn2_le 2
    have hsq2 : n ^ 2 * (36 * r) ≤ (34 * τ) ^ 2 := by
      calc
        n ^ 2 * (36 * r) ≤ n ^ 2 * s ^ 2 := Nat.mul_le_mul_left _ h36r_le_s2
        _ = (n * s) ^ 2 := by ring
        _ ≤ (34 * τ) ^ 2 := Nat.pow_le_pow_left hns_le_34τ 2
    have hE2τ2 : (E * τ) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left hEτ_le_2t 2
    have hprod6 : (36 * r) * n ^ 6 ≤ (36 * r) * (18939904 * t ^ 2 * r) := by
      calc
        (36 * r) * n ^ 6 = (n ^ 2) ^ 2 * (n ^ 2 * (36 * r)) := by ring
        _ ≤ (384 * E * r) ^ 2 * (34 * τ) ^ 2 := Nat.mul_le_mul hsq1 hsq2
        _ = (36 * r) * (4734976 * r * (E * τ) ^ 2) := by ring
        _ ≤ (36 * r) * (4734976 * r * (2 * t) ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE2τ2)
        _ = (36 * r) * (18939904 * t ^ 2 * r) := by ring
    exact Nat.le_of_mul_le_mul_left hprod6 (by omega : 0 < 36 * r)

/-- **Master Time–Workspace–Word-Length Lower Bound for Shift + Branching `StdInstr` Word RAM**:
For every `n ≥ 32`, word length `W ≥ 1`, step budget `t : ℕ`, read/write workspace `Work : Finset Int`,
and standard transdichotomous Word-RAM program `P : List StdInstr` (allowing arbitrary variable
shifts `shl`/`shr`, `udiv`, `mul`, bitwise ops, indirect `load`/`store`, and data-dependent `bltz`
branches) solving `{0, 1}` `n × n` `IntMatMulProblem` under `IntMatMulSolvedByStdWorkspace Work`:
`n ^ 6 ≤ 18939904 * t ^ 2 * (Work.card * W + Nat.log2 (P.length + 1) + 4)`. -/
theorem shortWordRAM_shift_branch_time_space_lower
    {n W t : ℕ} (hn : 32 ≤ n) (_hW : 1 ≤ W)
    (Work : Finset Int) (P : List StdInstr)
    (hSol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulSolvedByStdWorkspace Work A B P W t) :
    n ^ 6 ≤ 18939904 * t ^ 2 * (Work.card * W + Nat.log2 (P.length + 1) + 4) := by
  have hn_pos : 0 < n := by omega
  have ht_ge_sq : n ^ 2 + 1 ≤ t :=
    intMatMul_solvedByStd_steps_ge_sq P fun A B hA hB => (hSol A B hA hB).toSolvedByStd
  let r := Work.card * W + Nat.log2 (P.length + 1) + 4
  let k := 96 * r
  let g := n / 16
  let s := Nat.sqrt (k / 2)
  let τ := ((g + 1) * s) / 2
  have hr_ge4 : 4 ≤ r := by dsimp [r]; omega
  have hs_ge13 : 13 ≤ s := by
    have h169 : 13 * 13 ≤ k / 2 := by dsimp [k]; omega
    exact Nat.le_sqrt.mpr h169
  have hg_ge2 : 2 ≤ g := by dsimp [g]; omega
  have hτ_pos : 1 ≤ τ := by
    have : 39 ≤ (g + 1) * s := by nlinarith
    dsimp [τ]; omega
  let E := t / τ + 1
  have ht_lt_Eτ : t < E * τ := by
    dsimp [E]
    rw [Nat.succ_mul]
    have hmod := Nat.div_add_mod t τ
    have hlt := Nat.mod_lt t hτ_pos
    linarith
  let Snap := Fin (P.length + 1) × (Work → Fin (2 ^ W))
  let HitSet (σ : Snap) :
      Finset ((Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2)) :=
    Finset.univ.filter fun p =>
      IsBiRigid g g p.1 ∧ IsBiRigid g g p.2 ∧
      k ≤ ((runEpochTree Work hn_pos P τ σ.1.1 σ.2 ∅ (fun _ => 0)).evalLeaf p.1 p.2).1.card ∧
      ∀ ij ∈ ((runEpochTree Work hn_pos P τ σ.1.1 σ.2 ∅ (fun _ => 0)).evalLeaf p.1 p.2).1,
        (∑ u : Fin n, p.1 ij.1 u * p.2 u ij.2) =
          ((runEpochTree Work hn_pos P τ σ.1.1 σ.2 ∅ (fun _ => 0)).evalLeaf p.1 p.2).2 ij
  have hHit_card : ∀ σ : Snap, 2 ^ r * (HitSet σ).card ≤ 2 ^ (2 * (n * n)) := by
    intro σ
    refine inputTree_good_card_le hn r k le_rfl _ ?_
    calc
      (runEpochTree Work hn_pos P τ σ.1.1 σ.2 ∅ (fun _ => 0)).depth
        ≤ 2 * τ := runEpochTree_depth_le Work hn_pos P τ σ.1.1 σ.2 ∅ (fun _ => 0)
      _ ≤ (g + 1) * s := Nat.mul_div_le ((g + 1) * s) 2
  have hSnap_card : Fintype.card Snap = (P.length + 1) * 2 ^ (Work.card * W) := by
    dsimp [Snap]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, ← pow_mul, Nat.mul_comm W Work.card]
  have h6Snap_lt_2r : 6 * Fintype.card Snap < 2 ^ r := by
    rw [hSnap_card]
    have hlog : P.length + 1 < 2 ^ (Nat.log2 (P.length + 1) + 1) := Nat.lt_log2_self
    have h6 : 6 * (P.length + 1) < 2 ^ (Nat.log2 (P.length + 1) + 4) := by
      have h8 : 2 ^ (Nat.log2 (P.length + 1) + 4) =
          2 ^ (Nat.log2 (P.length + 1) + 1) * 8 := by
        rw [show Nat.log2 (P.length + 1) + 4 = (Nat.log2 (P.length + 1) + 1) + 3 by omega,
          pow_add]
        rfl
      omega
    calc
      6 * ((P.length + 1) * 2 ^ (Work.card * W))
        = 2 ^ (Work.card * W) * (6 * (P.length + 1)) := by ring
      _ < 2 ^ (Work.card * W) * 2 ^ (Nat.log2 (P.length + 1) + 4) :=
          Nat.mul_lt_mul_of_pos_left h6 (Nat.two_pow_pos _)
      _ = 2 ^ r := by dsimp [r]; rw [← pow_add, ← Nat.add_assoc]
  have hex_unhit : ∃ p ∈ goodRigidPairs n, ∀ σ : Snap, p ∉ HitSet σ := by
    by_contra hall
    push Not at hall
    have hsub : goodRigidPairs n ⊆ (Finset.univ : Finset Snap).biUnion HitSet := by
      refine Finset.subset_iff.mpr fun p hp => ?_
      rcases hall p hp with ⟨σ, hσ⟩
      exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ, hσ⟩
    have hle1 : (goodRigidPairs n).card ≤ ∑ σ : Snap, (HitSet σ).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hmul1 : 2 ^ r * (goodRigidPairs n).card ≤ Fintype.card Snap * 2 ^ (2 * (n * n)) := by
      calc
        2 ^ r * (goodRigidPairs n).card
          ≤ 2 ^ r * ∑ σ : Snap, (HitSet σ).card := Nat.mul_le_mul_left _ hle1
        _ = ∑ σ : Snap, 2 ^ r * (HitSet σ).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _σ : Snap, 2 ^ (2 * (n * n)) := Finset.sum_le_sum fun σ _ => hHit_card σ
        _ = Fintype.card Snap * 2 ^ (2 * (n * n)) := by simp
    have hgood6 := two_pow_lt_six_mul_goodRigidPairs hn
    have hcontra : 2 ^ r * 2 ^ (2 * (n * n)) < 6 * Fintype.card Snap * 2 ^ (2 * (n * n)) := by
      calc
        2 ^ r * 2 ^ (2 * (n * n))
          < 2 ^ r * (6 * (goodRigidPairs n).card) :=
            Nat.mul_lt_mul_of_pos_left hgood6 (Nat.two_pow_pos r)
        _ = 6 * (2 ^ r * (goodRigidPairs n).card) := by ring
        _ ≤ 6 * (Fintype.card Snap * 2 ^ (2 * (n * n))) := Nat.mul_le_mul_left 6 hmul1
        _ = 6 * Fintype.card Snap * 2 ^ (2 * (n * n)) := by ring
    have hlt_r := Nat.lt_of_mul_lt_mul_right hcontra
    omega
  rcases hex_unhit with ⟨⟨A, B⟩, hAB_good, hAB_nohit⟩
  have hAB_props : IsBiRigid g g A ∧ IsBiRigid g g B ∧ n * n ≤ 4 * f2ProdNonzeroCount A B := by
    simpa [goodRigidPairs, g] using hAB_good
  have hA_bin : ∀ i k, matZMod2ToInt A i k = 0 ∨ matZMod2ToInt A i k = 1 := fun i k => by
    dsimp [matZMod2ToInt]; by_cases h : A i k = 0 <;> simp [h]
  have hB_bin : ∀ k j, matZMod2ToInt B k j = 0 ∨ matZMod2ToInt B k j = 1 := fun k j => by
    dsimp [matZMod2ToInt]; by_cases h : B k j = 0 <;> simp [h]
  rcases hSol (matZMod2ToInt A) (matZMod2ToInt B) hA_bin hB_bin with
    ⟨hDisj, m_f, written_f, hex_AB, hout_AB⟩
  have hout_parity : ∀ ij : Fin n × Fin n,
      ((m_f (((1 + 2 * (n * n) + (ij.1.1 * n + ij.2.1) : ℕ) : Int))).toInt : ZMod 2) =
        ∑ u : Fin n, A ij.1 u * B u ij.2 := by
    intro ij
    have hij_out :
        (m_f (((1 + (IntMatMulProblem.input (matZMod2ToInt A, matZMod2ToInt B)).length +
          (ij.1.1 * n + ij.2.1) : ℕ) : Int))).toInt =
          ∑ k : Fin n, matZMod2ToInt A ij.1 k * matZMod2ToInt B k ij.2 := hout_AB ij.1 ij.2
    have hin_len : (IntMatMulProblem.input (matZMod2ToInt A, matZMod2ToInt B)).length =
        2 * (n * n) := by
      dsimp [IntMatMulProblem]
      rw [List.length_append, length_rowByRow_sq, length_rowByRow_sq, two_mul]
    rw [hin_len] at hij_out
    have hcast := congrArg (Int.cast (R := ZMod 2)) hij_out
    have hmat_cast : ∀ x : ZMod 2, ((if x = 0 then (0 : Int) else 1 : Int) : ZMod 2) = x := by
      intro x; fin_cases x <;> rfl
    push_cast at hcast
    refine hcast.trans (Finset.sum_congr rfl fun u _ => ?_)
    dsimp [matZMod2ToInt]; rw [hmat_cast, hmat_cast]
  have hmulti := execStdWorkspaceFull_multi_epoch Work hn_pos hDisj P A B m_f written_f
    hout_parity (by dsimp [k]; omega : 1 ≤ k) E t 0
    (loadWords W ((n : Int) :: IntMatMulProblem.input (matZMod2ToInt A, matZMod2ToInt B))) ∅
    ht_lt_Eτ hex_AB (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ _ _ => rfl)
  have hwf_le : written_f.card ≤ E * (k - 1) := by
    rcases hmulti with hle | ⟨σ, hHeavy, hAgree⟩
    · simpa using hle
    · exfalso
      apply hAB_nohit σ
      simp only [HitSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hAB_props.1, hAB_props.2.1, hHeavy, hAgree⟩
  have hnz_le := f2ProdNonzeroCount_le_written_card Work hDisj P A B hex_AB hout_AB
  have hn2_le_4Ek : n ^ 2 ≤ 384 * E * r := by
    have h1 : n * n ≤ 4 * (E * (k - 1)) :=
      hAB_props.2.2.trans ((Nat.mul_le_mul_left 4 hnz_le).trans (Nat.mul_le_mul_left 4 hwf_le))
    have h2 : E * (k - 1) ≤ E * (96 * r) := Nat.mul_le_mul_left E (by dsimp [k]; omega)
    have h3 : n * n ≤ 4 * (E * (96 * r)) := h1.trans (Nat.mul_le_mul_left 4 h2)
    calc
      n ^ 2 = n * n := sq n
      _ ≤ 4 * (E * (96 * r)) := h3
      _ = 384 * E * r := by ring
  have hs_upper : 48 * r < (s + 1) ^ 2 := by
    have h1 : k / 2 = 48 * r := by dsimp [k]; omega
    have h2 : k / 2 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (k / 2)
    rw [sq]; omega
  exact epoch_arith_combine hr_ge4 hs_ge13 hg_ge2 hτ_pos (by omega : n ^ 2 ≤ t) rfl
    (by dsimp [g]; omega) (by dsimp [τ]; omega) hs_upper hn2_le_4Ek

private lemma nat_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp
  · have hb_ne : b ≠ 0 := by omega
    exact (Nat.le_log2 hb_ne).mpr ((Nat.log2_self_le (by omega)).trans h)

/-- **Uniform `StdInstr` Time–Space Lower Bound (`n ≥ max 32 (P.length + 1)`, `W ≥ ⌊log₂ n⌋ + 1`)**:
Once `n ≥ max 32 (P.length + 1)` and `W ≥ Nat.log2 n + 1`, program-description overhead is absorbed
into `5 * W` and every uniform `StdInstr` program `P` solving `{0, 1}` `IntMatMulProblem` with
workspace `Work` in `t` steps satisfies `n ^ 6 ≤ 18939904 * t ^ 2 * ((Work.card + 5) * W)`. -/
theorem uniform_shortWordRAM_time_space_lower
    (P : List StdInstr) {n W t : ℕ} (Work : Finset Int)
    (hn : max 32 (P.length + 1) ≤ n) (hW : Nat.log2 n + 1 ≤ W)
    (hSol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulSolvedByStdWorkspace Work A B P W t) :
    n ^ 6 ≤ 18939904 * t ^ 2 * ((Work.card + 5) * W) := by
  have hn32 : 32 ≤ n := (le_max_left 32 (P.length + 1)).trans hn
  have hP_le : P.length + 1 ≤ n := (le_max_right 32 (P.length + 1)).trans hn
  have hW1 : 1 ≤ W := by omega
  have hbase := shortWordRAM_shift_branch_time_space_lower hn32 hW1 Work P hSol
  have hlog_le : Nat.log2 (P.length + 1) ≤ Nat.log2 n := nat_log2_mono hP_le
  have hr_le : Work.card * W + Nat.log2 (P.length + 1) + 4 ≤ (Work.card + 5) * W := by
    have h5W : Nat.log2 (P.length + 1) + 4 ≤ 5 * W := by omega
    calc
      Work.card * W + Nat.log2 (P.length + 1) + 4
        ≤ Work.card * W + 5 * W := by omega
      _ = (Work.card + 5) * W := by ring
  exact hbase.trans (Nat.mul_le_mul_left _ hr_le)

/-- Canonical non-vacuous short-word-length schedule `W_γ(n) = max (6 (⌊log₂ n⌋ + 1)) ⌈n^γ (⌊log₂ n⌋ + 1)⌉`
at word-capacity exponent `γ`. -/
noncomputable def shortWordSchedule (γ : ℝ) (n : ℕ) : ℕ :=
  max (6 * (Nat.log2 n + 1)) (Nat.ceil ((n : ℝ) ^ γ * ((Nat.log2 n + 1 : ℕ) : ℝ)))

private lemma shortWordSchedule_bounds {γ : ℝ} {n : ℕ} (hγ : 0 ≤ γ) (hn : 1 ≤ n) :
    Nat.log2 n + 1 ≤ shortWordSchedule γ n ∧
    (shortWordSchedule γ n : ℝ) ≤ 7 * (n : ℝ) ^ γ * ((Nat.log2 n + 1 : ℕ) : ℝ) := by
  refine ⟨(by omega : Nat.log2 n + 1 ≤ 6 * (Nat.log2 n + 1)).trans (le_max_left _ _), ?_⟩
  let L : ℝ := ((Nat.log2 n + 1 : ℕ) : ℝ)
  have hL_ge1 : (1 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast (show 1 ≤ Nat.log2 n + 1 by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn_ge1 hγ
  have hx_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ γ * L := one_le_mul_of_one_le_of_one_le hrpow_ge1 hL_ge1
  unfold shortWordSchedule
  rw [Nat.cast_max, max_le_iff]
  refine ⟨?_, ?_⟩
  · have h6cast : ((6 * (Nat.log2 n + 1) : ℕ) : ℝ) = (6 : ℝ) * L := by
      dsimp [L]; exact Nat.cast_mul 6 (Nat.log2 n + 1)
    rw [h6cast]
    nlinarith
  · have hceil : (Nat.ceil ((n : ℝ) ^ γ * L) : ℝ) ≤ (n : ℝ) ^ γ * L + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    dsimp only [L] at hceil hx_ge1
    linarith

/-- **Short-Word-RAM Lower Bound with `O(1)` Workspace Words (`0 ≤ γ`, Shift + Branching)**:
For every uniform `StdInstr` program `P`, word-capacity exponent `0 ≤ γ` (in particular every
`0 ≤ γ ≤ 1 / 3` from `W = Θ(log n)` through `W = Θ(n^{1/3} log n)`), workspace budget `S₀ : ℕ`,
and `n ≥ max 32 (P.length + 1)`, if `P` solves `{0, 1}` `IntMatMulProblem` at word length
`shortWordSchedule γ n` using `Work.card ≤ S₀` workspace words in `t` steps, then
`(n : ℝ) ^ (6 - γ) ≤ (132579328 * (S₀ + 5) : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) * (t : ℝ) ^ 2`. -/
theorem uniform_shortWordRAM_bounded_workspace_rpow_lower
    (P : List StdInstr) {γ : ℝ} (hγ : 0 ≤ γ) (S₀ : ℕ)
    {n t : ℕ} (Work : Finset Int)
    (hn : max 32 (P.length + 1) ≤ n) (hWork : Work.card ≤ S₀)
    (hSol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulSolvedByStdWorkspace Work A B P (shortWordSchedule γ n) t) :
    (n : ℝ) ^ (6 - γ) ≤
      (132579328 * (S₀ + 5) : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) * (t : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by have := (le_max_left 32 (P.length + 1)).trans hn; omega
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rcases shortWordSchedule_bounds hγ hn1 with ⟨hW_lo, hW_hi⟩
  have hnat := uniform_shortWordRAM_time_space_lower P Work hn hW_lo hSol
  have hnat_S : n ^ 6 ≤ 18939904 * t ^ 2 * ((S₀ + 5) * shortWordSchedule γ n) :=
    hnat.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
  have hR : ((n : ℝ) ^ (6 : ℕ)) ≤
      (18939904 : ℝ) * (t : ℝ) ^ 2 * ((S₀ + 5 : ℝ) * (shortWordSchedule γ n : ℝ)) := by
    exact_mod_cast hnat_S
  have hrpow_pos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos_R γ
  have hpow6 : (n : ℝ) ^ (6 - γ) * (n : ℝ) ^ γ = ((n : ℝ) ^ (6 : ℕ)) := by
    rw [← Real.rpow_add hn_pos_R, sub_add_cancel]
    exact Real.rpow_natCast (n : ℝ) 6
  apply le_of_mul_le_mul_right _ hrpow_pos
  rw [hpow6]
  calc
    ((n : ℝ) ^ (6 : ℕ))
      ≤ (18939904 : ℝ) * (t : ℝ) ^ 2 * ((S₀ + 5 : ℝ) * (shortWordSchedule γ n : ℝ)) := hR
    _ ≤ (18939904 : ℝ) * (t : ℝ) ^ 2 *
          ((S₀ + 5 : ℝ) * (7 * (n : ℝ) ^ γ * ((Nat.log2 n + 1 : ℕ) : ℝ))) := by
        gcongr
    _ = ((132579328 * (S₀ + 5) : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) * (t : ℝ) ^ 2) *
          (n : ℝ) ^ γ := by ring

/-- **Short-Word-RAM Superquadratic Lower Bound with `O(n)` Workspace Words (`0 ≤ γ < 1`)**:
For every uniform `StdInstr` program `P`, word-capacity exponent `0 ≤ γ`, linear workspace factor
`C_S : ℕ` (`Work.card ≤ C_S * n`), and `n ≥ max 32 (P.length + 1)`, solving `{0, 1}`
`IntMatMulProblem` at word length `shortWordSchedule γ n` in `t` steps requires
`(n : ℝ) ^ (5 - γ) ≤ (132579328 * (C_S + 5) : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) * (t : ℝ) ^ 2`. -/
theorem uniform_shortWordRAM_linear_workspace_rpow_lower
    (P : List StdInstr) {γ : ℝ} (hγ : 0 ≤ γ) (C_S : ℕ)
    {n t : ℕ} (Work : Finset Int)
    (hn : max 32 (P.length + 1) ≤ n) (hWork : Work.card ≤ C_S * n)
    (hSol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulSolvedByStdWorkspace Work A B P (shortWordSchedule γ n) t) :
    (n : ℝ) ^ (5 - γ) ≤
      (132579328 * (C_S + 5) : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) * (t : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by have := (le_max_left 32 (P.length + 1)).trans hn; omega
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rcases shortWordSchedule_bounds hγ hn1 with ⟨hW_lo, hW_hi⟩
  have hnat := uniform_shortWordRAM_time_space_lower P Work hn hW_lo hSol
  have hWork_n : Work.card + 5 ≤ (C_S + 5) * n := by nlinarith
  have hnat_S : n ^ 6 ≤ 18939904 * t ^ 2 * (((C_S + 5) * n) * shortWordSchedule γ n) :=
    hnat.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hWork_n))
  have hR : ((n : ℝ) ^ (6 : ℕ)) ≤
      (18939904 : ℝ) * (t : ℝ) ^ 2 * (((C_S + 5 : ℝ) * (n : ℝ)) * (shortWordSchedule γ n : ℝ)) := by
    exact_mod_cast hnat_S
  have hrpow_pos : 0 < (n : ℝ) ^ (1 + γ) := Real.rpow_pos_of_pos hn_pos_R (1 + γ)
  have hpow6 : (n : ℝ) ^ (5 - γ) * (n : ℝ) ^ (1 + γ) = ((n : ℝ) ^ (6 : ℕ)) := by
    rw [← Real.rpow_add hn_pos_R]
    have hsum : (5 - γ) + (1 + γ) = ((6 : ℕ) : ℝ) := by push_cast; ring
    rw [hsum]
    exact Real.rpow_natCast (n : ℝ) 6
  have hpow1g : (n : ℝ) * (n : ℝ) ^ γ = (n : ℝ) ^ (1 + γ) := by
    calc
      (n : ℝ) * (n : ℝ) ^ γ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ γ := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + γ) := (Real.rpow_add hn_pos_R 1 γ).symm
  apply le_of_mul_le_mul_right _ hrpow_pos
  rw [hpow6]
  calc
    ((n : ℝ) ^ (6 : ℕ))
      ≤ (18939904 : ℝ) * (t : ℝ) ^ 2 *
          (((C_S + 5 : ℝ) * (n : ℝ)) * (shortWordSchedule γ n : ℝ)) := hR
    _ ≤ (18939904 : ℝ) * (t : ℝ) ^ 2 *
          (((C_S + 5 : ℝ) * (n : ℝ)) * (7 * (n : ℝ) ^ γ * ((Nat.log2 n + 1 : ℕ) : ℝ))) := by
        gcongr
    _ = ((132579328 * (C_S + 5) : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) * (t : ℝ) ^ 2) *
          ((n : ℝ) * (n : ℝ) ^ γ) := by ring
    _ = ((132579328 * (C_S + 5) : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) * (t : ℝ) ^ 2) *
          (n : ℝ) ^ (1 + γ) := by rw [hpow1g]

/-! ### Non-Vacuity & Tightness Witnesses for `IntMatMulSolvedByStdWorkspace` -/

/-- Static workspace & write-once-output checker for direct (non-indirect, non-branching)
`StdInstr` blocks. -/
def checkDirectWorkspaceInstr (Work : Finset Int) (n : ℕ)
    (ins : StdInstr) (written : Finset Int) : Option (Finset Int) :=
  let ok (a : Int) : Bool := !isMatMulOutAddr n a
  let wr (dst : Int) : Option (Finset Int) :=
    if dst ∈ Work then some written
    else if isMatMulOutAddr n dst && decide (dst ∉ written) then some (insert dst written)
    else none
  match ins with
  | .one i | .const i _ => wr i
  | .add i j k | .sub i j k | .mul i j k | .udiv i j k
  | .bitAnd i j k | .bitOr i j k | .bitXor i j k
  | .shl i j k | .shr i j k =>
      if ok j && ok k then wr i else none
  | .load _ _ | .store _ _ | .bltz _ _ | .accept | .reject => none

/-- Fold `checkDirectWorkspaceInstr` across a straight-line instruction list. -/
def checkDirectWorkspaceList (Work : Finset Int) (n : ℕ) :
    List StdInstr → Finset Int → Option (Finset Int)
  | [], written => some written
  | ins :: rest, written =>
    match checkDirectWorkspaceInstr Work n ins written with
    | some written' => checkDirectWorkspaceList Work n rest written'
    | none => none

private lemma checkDirectWorkspaceList_append (Work : Finset Int) (n : ℕ)
    (xs ys : List StdInstr) (written : Finset Int) :
    checkDirectWorkspaceList Work n (xs ++ ys) written =
      (checkDirectWorkspaceList Work n xs written).bind (checkDirectWorkspaceList Work n ys) := by
  induction xs generalizing written with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.cons_append, checkDirectWorkspaceList]
    cases checkDirectWorkspaceInstr Work n ins written with
    | none => rfl
    | some w' => exact ih w'

private lemma execStdWorkspaceFull_of_checkDirect {W n : ℕ} (Work : Finset Int)
    (P₀ B P₂ : List StdInstr) :
    ∀ (t : ℕ) (m : Int → BitVec W) (written written' : Finset Int),
      checkDirectWorkspaceList Work n B written = some written' →
      ∃ m' : Int → BitVec W,
        runStraightLine B m = some m' ∧
        execStdWorkspaceFull Work n (P₀ ++ B ++ P₂) (B.length + t) P₀.length m written =
          execStdWorkspaceFull Work n (P₀ ++ B ++ P₂) t (P₀.length + B.length) m' written' := by
  induction B generalizing P₀ with
  | nil =>
    intro t m written written' hchk
    simp only [checkDirectWorkspaceList, Option.some.injEq] at hchk
    subst hchk
    exact ⟨m, rfl, by simp⟩
  | cons ins rest ih =>
    intro t m written written' hchk
    simp only [checkDirectWorkspaceList] at hchk
    cases h1 : checkDirectWorkspaceInstr Work n ins written with
    | none => simp [h1] at hchk
    | some w₁ =>
      simp only [h1] at hchk
      have hget : (P₀ ++ (ins :: rest) ++ P₂).getD P₀.length .reject = ins := by
        rw [List.append_assoc]; simp [List.getD_eq_getElem?_getD]
      have hwr_eq : ∀ (dst : Int) (v : BitVec W),
          (if dst ∈ Work then some written
           else if isMatMulOutAddr n dst && decide (dst ∉ written) then some (insert dst written)
           else none) = some w₁ →
          writeStdWorkspace Work n P₀.length m written dst v =
            some (P₀.length + 1, (fun x => if x = dst then v else m x), w₁) := by
        intro dst v hw
        unfold writeStdWorkspace
        by_cases hdW : dst ∈ Work
        · simp only [hdW, ↓reduceIte, Option.some.injEq] at hw ⊢; subst hw; rfl
        · simp only [hdW, ↓reduceIte] at hw ⊢
          by_cases hdO : (isMatMulOutAddr n dst && decide (dst ∉ written)) = true
          · simp only [hdO, ↓reduceIte, Option.some.injEq] at hw ⊢
            subst hw; rfl
          · simp only [eq_false hdO, ↓reduceIte] at hw; cases hw
      have hbin_chk : ∀ (i j k : Int) (v : BitVec W),
          (if (!isMatMulOutAddr n j) && (!isMatMulOutAddr n k) then
            if i ∈ Work then some written
            else if isMatMulOutAddr n i && decide (i ∉ written) then some (insert i written)
            else none
           else none) = some w₁ →
          (!isMatMulOutAddr n j && !isMatMulOutAddr n k) = true ∧
          writeStdWorkspace Work n P₀.length m written i v =
            some (P₀.length + 1, (fun x => if x = i then v else m x), w₁) := by
        intro i j k v hbi
        by_cases hok : ((!isMatMulOutAddr n j) && (!isMatMulOutAddr n k)) = true
        · simp only [hok, ↓reduceIte] at hbi
          exact ⟨hok, hwr_eq i v hbi⟩
        · simp only [eq_false hok, ↓reduceIte] at hbi; cases hbi
      have hstep : ∃ m₁ : Int → BitVec W,
          stepStraightLine ins m = some m₁ ∧
          (ins ≠ .accept ∧ ins ≠ .reject) ∧
          stepStdWorkspace Work n (P₀ ++ (ins :: rest) ++ P₂) P₀.length m written =
            some (P₀.length + 1, m₁, w₁) := by
        cases ins with
        | one i =>
          simp only [checkDirectWorkspaceInstr] at h1
          exact ⟨_, rfl, ⟨StdInstr.noConfusion, StdInstr.noConfusion⟩, by
            unfold stepStdWorkspace; rw [hget]; dsimp only; exact hwr_eq i 1 h1⟩
        | const i c =>
          simp only [checkDirectWorkspaceInstr] at h1
          exact ⟨_, rfl, ⟨StdInstr.noConfusion, StdInstr.noConfusion⟩, by
            unfold stepStdWorkspace; rw [hget]; dsimp only; exact hwr_eq i (BitVec.ofNat W c) h1⟩
        | add i j k =>
          rcases hbin_chk i j k (m j + m k) (by simpa [checkDirectWorkspaceInstr] using h1) with
            ⟨hok, hw⟩
          exact ⟨_, rfl, ⟨StdInstr.noConfusion, StdInstr.noConfusion⟩, by
            unfold stepStdWorkspace; rw [hget]; dsimp only; simp only [hok, ↓reduceIte]; exact hw⟩
        | sub i j k =>
          rcases hbin_chk i j k (m j - m k) (by simpa [checkDirectWorkspaceInstr] using h1) with
            ⟨hok, hw⟩
          exact ⟨_, rfl, ⟨StdInstr.noConfusion, StdInstr.noConfusion⟩, by
            unfold stepStdWorkspace; rw [hget]; dsimp only; simp only [hok, ↓reduceIte]; exact hw⟩
        | mul i j k =>
          rcases hbin_chk i j k (m j * m k) (by simpa [checkDirectWorkspaceInstr] using h1) with
            ⟨hok, hw⟩
          exact ⟨_, rfl, ⟨StdInstr.noConfusion, StdInstr.noConfusion⟩, by
            unfold stepStdWorkspace; rw [hget]; dsimp only; simp only [hok, ↓reduceIte]; exact hw⟩
        | udiv i j k =>
          rcases hbin_chk i j k (BitVec.ofNat W ((m j).toNat / (m k).toNat))
            (by simpa [checkDirectWorkspaceInstr] using h1) with ⟨hok, hw⟩
          exact ⟨_, rfl, ⟨StdInstr.noConfusion, StdInstr.noConfusion⟩, by
            unfold stepStdWorkspace; rw [hget]; dsimp only; simp only [hok, ↓reduceIte]; exact hw⟩
        | bitAnd i j k =>
          rcases hbin_chk i j k (m j &&& m k) (by simpa [checkDirectWorkspaceInstr] using h1) with
            ⟨hok, hw⟩
          exact ⟨_, rfl, ⟨StdInstr.noConfusion, StdInstr.noConfusion⟩, by
            unfold stepStdWorkspace; rw [hget]; dsimp only; simp only [hok, ↓reduceIte]; exact hw⟩
        | bitOr i j k =>
          rcases hbin_chk i j k (m j ||| m k) (by simpa [checkDirectWorkspaceInstr] using h1) with
            ⟨hok, hw⟩
          exact ⟨_, rfl, ⟨StdInstr.noConfusion, StdInstr.noConfusion⟩, by
            unfold stepStdWorkspace; rw [hget]; dsimp only; simp only [hok, ↓reduceIte]; exact hw⟩
        | bitXor i j k =>
          rcases hbin_chk i j k (m j ^^^ m k) (by simpa [checkDirectWorkspaceInstr] using h1) with
            ⟨hok, hw⟩
          exact ⟨_, rfl, ⟨StdInstr.noConfusion, StdInstr.noConfusion⟩, by
            unfold stepStdWorkspace; rw [hget]; dsimp only; simp only [hok, ↓reduceIte]; exact hw⟩
        | shl i j k =>
          rcases hbin_chk i j k (m j <<< (m k).toNat)
            (by simpa [checkDirectWorkspaceInstr] using h1) with ⟨hok, hw⟩
          exact ⟨_, rfl, ⟨StdInstr.noConfusion, StdInstr.noConfusion⟩, by
            unfold stepStdWorkspace; rw [hget]; dsimp only; simp only [hok, ↓reduceIte]; exact hw⟩
        | shr i j k =>
          rcases hbin_chk i j k (m j >>> (m k).toNat)
            (by simpa [checkDirectWorkspaceInstr] using h1) with ⟨hok, hw⟩
          exact ⟨_, rfl, ⟨StdInstr.noConfusion, StdInstr.noConfusion⟩, by
            unfold stepStdWorkspace; rw [hget]; dsimp only; simp only [hok, ↓reduceIte]; exact hw⟩
        | load _ _ => simp [checkDirectWorkspaceInstr] at h1
        | store _ _ => simp [checkDirectWorkspaceInstr] at h1
        | bltz _ _ => simp [checkDirectWorkspaceInstr] at h1
        | accept => simp [checkDirectWorkspaceInstr] at h1
        | reject => simp [checkDirectWorkspaceInstr] at h1
      rcases hstep with ⟨m₁, hsl₁, ⟨hneA, hneR⟩, hws₁⟩
      have ih_res := ih (P₀ ++ [ins]) t m₁ w₁ written' hchk
      rcases ih_res with ⟨m', hrun_rest, hex_rest⟩
      refine ⟨m', ?_, ?_⟩
      · simp only [runStraightLine, hsl₁]; exact hrun_rest
      · have hlen : (ins :: rest).length + t = (rest.length + t) + 1 := by
          simp [Nat.add_assoc, Nat.add_comm]
        rw [hlen, execStdWorkspaceFull, hget]
        cases ins
        case accept => exact False.elim (hneA rfl)
        case reject => exact False.elim (hneR rfl)
        all_goals
          simp only [hws₁]
          simpa [List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hex_rest

/-- Any `SolvedByStd` certificate for a direct straight-line program `B ++ [.accept]` with
`checkDirectWorkspaceList Work n B ∅ = some written_f` upgrades immediately to
`IntMatMulSolvedByStdWorkspace`. -/
theorem solvedByStd_upgrade_workspace {W n : ℕ} (Work : Finset Int)
    (hDisj : ∀ a ∈ Work, isMatMulInAddr n a = false ∧ isMatMulOutAddr n a = false)
    (B : List StdInstr) {written_f : Finset Int}
    (hchk : checkDirectWorkspaceList Work n B ∅ = some written_f)
    (A B_mat : Fin n → Fin n → Int)
    (hSol : IntMatMulProblem.SolvedByStd (n := n) (A, B_mat) (B ++ [.accept]) W (B.length + 1)) :
    IntMatMulSolvedByStdWorkspace Work A B_mat (B ++ [.accept]) W (B.length + 1) := by
  let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A, B_mat))
  obtain ⟨m_f, hrunB, hexWS⟩ :=
    execStdWorkspaceFull_of_checkDirect Work [] B [.accept] 1 m₀ ∅ written_f hchk
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hexWS
  have hget : (B ++ [StdInstr.accept]).getD B.length .reject = .accept := by
    simp [List.getD_eq_getElem?_getD]
  have hexWS_done :
      execStdWorkspaceFull Work n (B ++ [.accept]) (B.length + 1) 0 m₀ ∅ =
        some (true, m_f, written_f) := by
    rw [hexWS, execStdWorkspaceFull, hget]
  have hexStd_done : execStd (B ++ [.accept]) (B.length + 1) 0 m₀ = some (true, m_f) :=
    execStd_straightLine_accept B m₀ m_f hrunB
  rcases hSol with ⟨_, m_sol, hex_sol, _, hout⟩
  have hm_eq : m_f = m_sol := by
    rw [hexStd_done] at hex_sol
    injection hex_sol with hEq
    exact (Prod.mk.inj hEq).2
  subst hm_eq
  exact ⟨hDisj, m_f, written_f, hexWS_done, hout⟩

/-- The `2 n + 5` negative workspace registers `{-5, …, -1} ∪ {-(10 + 2 n - 1), …, -10}` used by
`quadraticPackedMatMulProg`. -/
def quadWorkSet (n : ℕ) : Finset Int :=
  ({-1, -2, -3, -4, -5} : Finset Int) ∪
  (Finset.range (2 * n)).map
    ⟨fun k : ℕ => -(((10 + k : ℕ) : Int)),
     fun (a : ℕ) (b : ℕ) (h : -(((10 + a : ℕ) : Int)) = -(((10 + b : ℕ) : Int))) => by omega⟩

theorem card_quadWorkSet (n : ℕ) : (quadWorkSet n).card = 2 * n + 5 := by
  unfold quadWorkSet
  have hdisj : Disjoint ({-1, -2, -3, -4, -5} : Finset Int)
      ((Finset.range (2 * n)).map
        ⟨fun k : ℕ => -(((10 + k : ℕ) : Int)),
         fun (a : ℕ) (b : ℕ) (h : -(((10 + a : ℕ) : Int)) = -(((10 + b : ℕ) : Int))) => by omega⟩) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_map.mp hx2 with ⟨k, _, rfl⟩
    change (-(((10 + k : ℕ) : Int))) ∈ ({-1, -2, -3, -4, -5} : Finset Int) at hx1
    simp at hx1
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_range]
  have h5 : ({-1, -2, -3, -4, -5} : Finset Int).card = 5 := by decide
  omega

private def tsCellA (n : ℕ) (i k : Fin n) : Int := ((1 + (i.1 * n + k.1) : ℕ) : Int)
private def tsCellB (n : ℕ) (k j : Fin n) : Int := ((1 + n * n + (k.1 * n + j.1) : ℕ) : Int)
private def tsCellOut (n : ℕ) (i j : Fin n) : Int := ((1 + 2 * (n * n) + (i.1 * n + j.1) : ℕ) : Int)

/-- **`O(n)`-Workspace Tightness Witness at `γ = 1` (`W = Θ(n log n)`, `t = 9 n² + 4 n + 4`)**:
`quadraticPackedMatMulProg n hn S` solves nonnegative `M`-bounded `IntMatMulProblem` under
`IntMatMulSolvedByStdWorkspace (quadWorkSet n)` (`(quadWorkSet n).card = 2 * n + 5`), certifying
that `uniform_shortWordRAM_linear_workspace_rpow_lower` is tight right at the linear-word threshold
`γ = 1`. -/
theorem quadraticPackedMatMulProg_solvesWorkspace {n M S W : ℕ} (hn : 0 < n)
    (hS : n * M ^ 2 < 2 ^ S) (hW : (2 * n - 1) * S + 1 ≤ W)
    (A B : Fin n → Fin n → Int)
    (hA_nn : ∀ i k, 0 ≤ A i k) (hA_le : ∀ i k, (A i k).toNat ≤ M)
    (hB_nn : ∀ k j, 0 ≤ B k j) (hB_le : ∀ k j, (B k j).toNat ≤ M) :
    IntMatMulSolvedByStdWorkspace (quadWorkSet n) A B
      (quadraticPackedMatMulProg n hn S) W (9 * n ^ 2 + 4 * n + 4) := by
  have hneg_lt0 : ∀ a ∈ quadWorkSet n, a < 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha5 | haR
    · simp at ha5; omega
    · rcases Finset.mem_map.mp haR with ⟨k, _, rfl⟩
      change (-(((10 + k : ℕ) : Int))) < 0
      omega
  have hDisj : ∀ a ∈ quadWorkSet n, isMatMulInAddr n a = false ∧ isMatMulOutAddr n a = false := by
    intro a ha
    have hlt := hneg_lt0 a ha
    exact ⟨by unfold isMatMulInAddr; simp; omega, by unfold isMatMulOutAddr; simp; omega⟩
  have hnotOutNeg : ∀ a : Int, a ≤ 0 → (!isMatMulOutAddr n a) = true := by
    intro a ha; unfold isMatMulOutAddr; simp; omega
  have hnotOutNegF : ∀ a : Int, a ≤ 0 → isMatMulOutAddr n a = false := by
    intro a ha; unfold isMatMulOutAddr; simp; omega
  have hmemFixed : (-1 : Int) ∈ quadWorkSet n ∧ (-2 : Int) ∈ quadWorkSet n ∧
      (-3 : Int) ∈ quadWorkSet n ∧ (-4 : Int) ∈ quadWorkSet n ∧
      (-5 : Int) ∈ quadWorkSet n := by
    unfold quadWorkSet; simp
  rcases hmemFixed with ⟨hW1, hW2, hW3, hW4, hW5⟩
  have hmemDyn : ∀ k : ℕ, k < 2 * n → (-(((10 + k : ℕ) : Int))) ∈ quadWorkSet n := by
    intro k hk
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
  have hRadixPack : ∀ {k : ℕ} (dst : Int) (addrs : Fin k → Int) (w : Finset Int),
      dst ∈ quadWorkSet n →
      (∀ u : Fin k, (!isMatMulOutAddr n (addrs u)) = true) →
      checkDirectWorkspaceList (quadWorkSet n) n (emitRadixPack dst addrs) w = some w := by
    intro k
    induction k with
    | zero =>
      intro dst _ w hdst _
      change checkDirectWorkspaceList (quadWorkSet n) n [.const dst 0, .const (-5) 1] w = some w
      simp [checkDirectWorkspaceList, checkDirectWorkspaceInstr, hdst, hW5]
    | succ k ih =>
      intro dst addrs w hdst haddrs
      change checkDirectWorkspaceList (quadWorkSet n) n
        (emitRadixPack dst (fun t : Fin k => addrs t.castSucc) ++
          [.mul (-4) (addrs (Fin.last k)) (-5),
           .add dst dst (-4),
           .mul (-5) (-5) (-1)]) w = some w
      rw [checkDirectWorkspaceList_append,
        ih dst (fun t : Fin k => addrs t.castSucc) w hdst (fun u => haddrs u.castSucc),
        Option.bind_some]
      have hok_a : (!isMatMulOutAddr n (addrs (Fin.last k))) = true := haddrs (Fin.last k)
      have hok_5 : (!isMatMulOutAddr n (-5)) = true := hnotOutNeg (-5) (by omega)
      have hok_4 : (!isMatMulOutAddr n (-4)) = true := hnotOutNeg (-4) (by omega)
      have hok_1 : (!isMatMulOutAddr n (-1)) = true := hnotOutNeg (-1) (by omega)
      have hok_d : (!isMatMulOutAddr n dst) = true := hnotOutNeg dst (le_of_lt (hneg_lt0 dst hdst))
      simp [checkDirectWorkspaceList, checkDirectWorkspaceInstr,
        hdst, hW4, hW5, hok_a, hok_5, hok_4, hok_1, hok_d]
  have hRows : ∀ (m : ℕ) (hm : m ≤ n),
      checkDirectWorkspaceList (quadWorkSet n) n (emitPackAllRows n m hm) ∅ = some ∅ := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [emitPackAllRows, checkDirectWorkspaceList_append,
        ih (Nat.le_of_succ_le hm), Option.bind_some]
      refine hRadixPack _ _ ∅ ?_ (fun k => ?_)
      · change (-(((10 + m : ℕ) : Int))) ∈ quadWorkSet n
        exact hmemDyn m (by omega)
      · change (!isMatMulOutAddr n (((1 + (m * n + k.1) : ℕ) : Int))) = true
        unfold isMatMulOutAddr
        have hlt : m * n + k.1 < n * n := by
          calc m * n + k.1 < m * n + n := Nat.add_lt_add_left k.2 _
            _ = (m + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n hm
        simp; omega
  have hCols : ∀ (m : ℕ) (hm : m ≤ n),
      checkDirectWorkspaceList (quadWorkSet n) n (emitPackAllCols n hn m hm) ∅ = some ∅ := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [emitPackAllCols, checkDirectWorkspaceList_append,
        ih (Nat.le_of_succ_le hm), Option.bind_some]
      refine hRadixPack _ _ ∅ ?_ (fun u => ?_)
      · have heq_reg : (- (10 + (n : Int) + (m : Int))) = (-(((10 + (n + m) : ℕ) : Int))) := by
          push_cast; ring
        change (- (10 + (n : Int) + (m : Int))) ∈ quadWorkSet n
        rw [heq_reg]
        exact hmemDyn (n + m) (by omega)
      · change (!isMatMulOutAddr n (((1 + n * n + ((n - 1 - u.1) * n + m) : ℕ) : Int))) = true
        unfold isMatMulOutAddr
        have hlt : (n - 1 - u.1) * n + m < n * n := by
          have hr : n - 1 - u.1 < n := by omega
          calc (n - 1 - u.1) * n + m < (n - 1 - u.1) * n + n := Nat.add_lt_add_left hm _
            _ = (n - 1 - u.1 + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n hr
        simp; omega
  let outUpTo (t : ℕ) : Finset Int :=
    (Finset.range t).map
      ⟨fun idx : ℕ => (((1 + 2 * (n * n) + idx : ℕ) : Int)),
       fun (a : ℕ) (b : ℕ)
         (h : (((1 + 2 * (n * n) + a : ℕ) : Int)) = (((1 + 2 * (n * n) + b : ℕ) : Int))) => by
           omega⟩
  have hExts : ∀ (t : ℕ) (ht : t ≤ n * n),
      checkDirectWorkspaceList (quadWorkSet n) n (emitExtractEntries n hn t ht) ∅ =
        some (outUpTo t) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have hij_t : (t / n) * n + t % n = t := by rw [Nat.mul_comm _ n, Nat.div_add_mod]
      have h2nn : 2 * n * n = 2 * (n * n) := Nat.mul_assoc 2 n n
      change checkDirectWorkspaceList (quadWorkSet n) n
        (emitExtractEntries n hn t (Nat.le_of_succ_le ht) ++
          [.mul (-4) (- (10 + ((t / n : ℕ) : Int))) (- (10 + (n : Int) + ((t % n : ℕ) : Int))),
           .shr (-4) (-4) (-3),
           .bitAnd (((1 + 2 * n * n + ((t / n) * n + t % n) : ℕ) : Int)) (-4) (-2)]) ∅ =
        some (outUpTo (t + 1))
      rw [checkDirectWorkspaceList_append, ih (Nat.le_of_succ_le ht), Option.bind_some,
        hij_t, h2nn]
      let outAddr : Int := (((1 + 2 * (n * n) + t : ℕ) : Int))
      have hdiv_nn : (0 : Int) ≤ ((t / n : ℕ) : Int) := Nat.cast_nonneg _
      have hmod_nn : (0 : Int) ≤ ((t % n : ℕ) : Int) := Nat.cast_nonneg _
      have hn_nn : (0 : Int) ≤ (n : Int) := Nat.cast_nonneg _
      have hok_rF : isMatMulOutAddr n (- (10 + ((t / n : ℕ) : Int))) = false :=
        hnotOutNegF _ (by linarith)
      have hok_cF : isMatMulOutAddr n (- (10 + (n : Int) + ((t % n : ℕ) : Int))) = false :=
        hnotOutNegF _ (by linarith)
      have hok_4F : isMatMulOutAddr n (-4) = false := hnotOutNegF (-4) (by omega)
      have hok_3F : isMatMulOutAddr n (-3) = false := hnotOutNegF (-3) (by omega)
      have hok_2F : isMatMulOutAddr n (-2) = false := hnotOutNegF (-2) (by omega)
      have hout_notW : outAddr ∉ quadWorkSet n := by
        intro hm
        have hlt0 : (((1 + 2 * (n * n) + t : ℕ) : Int)) < 0 := hneg_lt0 outAddr hm
        omega
      have hout_isO : isMatMulOutAddr n outAddr = true := by
        unfold isMatMulOutAddr; simp; omega
      have hout_fresh : outAddr ∉ outUpTo t := by
        intro hm
        rcases Finset.mem_map.mp hm with ⟨idx, hidx, hEq⟩
        have hlt := Finset.mem_range.mp hidx
        change (((1 + 2 * (n * n) + idx : ℕ) : Int)) = (((1 + 2 * (n * n) + t : ℕ) : Int)) at hEq
        omega
      have hins_eq : insert outAddr (outUpTo t) = outUpTo (t + 1) := by
        dsimp [outUpTo, outAddr]
        rw [Finset.range_add_one, Finset.map_insert]
        rfl
      change checkDirectWorkspaceList (quadWorkSet n) n
        [.mul (-4) (- (10 + ((t / n : ℕ) : Int))) (- (10 + (n : Int) + ((t % n : ℕ) : Int))),
         .shr (-4) (-4) (-3),
         .bitAnd outAddr (-4) (-2)] (outUpTo t) = some (outUpTo (t + 1))
      simp only [checkDirectWorkspaceList, checkDirectWorkspaceInstr,
        hok_rF, hok_cF, hok_4F, hok_3F, hok_2F,
        Bool.not_false, Bool.and_self, ↓reduceIte, hW4, hout_notW, hout_isO,
        Bool.true_and, decide_eq_true_eq, hout_fresh, not_false_eq_true, hins_eq]
  let body : List StdInstr :=
    [StdInstr.const (-1) (2 ^ S),
     StdInstr.const (-2) (2 ^ S - 1),
     StdInstr.const (-3) ((n - 1) * S)] ++
    emitPackAllRows n n le_rfl ++
    emitPackAllCols n hn n le_rfl ++
    emitExtractEntries n hn (n * n) le_rfl
  have hchk_body : checkDirectWorkspaceList (quadWorkSet n) n body ∅ = some (outUpTo (n * n)) := by
    have hinit : checkDirectWorkspaceList (quadWorkSet n) n
        [.const (-1) (2 ^ S), .const (-2) (2 ^ S - 1), .const (-3) ((n - 1) * S)] ∅ =
        some ∅ := by
      simp [checkDirectWorkspaceList, checkDirectWorkspaceInstr, hW1, hW2, hW3]
    dsimp only [body]
    simp only [checkDirectWorkspaceList_append, hinit, Option.bind_some,
      hRows n le_rfl, hCols n le_rfl, hExts (n * n) le_rfl]
  have hprog_eq : quadraticPackedMatMulProg n hn S = body ++ [.accept] := by
    change ([StdInstr.const (-1) (2 ^ S), StdInstr.const (-2) (2 ^ S - 1),
        StdInstr.const (-3) ((n - 1) * S)] ++
      emitPackAllRows n n le_rfl ++ emitPackAllCols n hn n le_rfl ++
      emitExtractEntries n hn (n * n) le_rfl ++ [.accept]) = body ++ [.accept]
    simp only [body, List.append_assoc]
  have hlen_eq : body.length + 1 = 9 * n ^ 2 + 4 * n + 4 := by
    have h := length_quadraticPackedMatMulProg n hn S
    rw [hprog_eq, List.length_append, List.length_singleton] at h
    exact h
  rw [hprog_eq, ← hlen_eq]
  exact solvedByStd_upgrade_workspace (quadWorkSet n) hDisj body hchk_body A B
    (by rw [← hprog_eq, hlen_eq]; exact intMatMul_solvedByStd_quadratic hn hS hW A B hA_nn hA_le hB_nn hB_le)

private def emitCubicDotLoop (n : ℕ) (i j : Fin n) : (k : ℕ) → (hk : k ≤ n) → List StdInstr
  | 0, _ => [.const (-1) 0]
  | k + 1, hk =>
    emitCubicDotLoop n i j k (Nat.le_of_succ_le hk) ++
      [.mul (-2) (tsCellA n i ⟨k, hk⟩) (tsCellB n ⟨k, hk⟩ j),
       .add (-1) (-1) (-2)]

private def emitCubicAllEntries (n : ℕ) (hn : 0 < n) : (t : ℕ) → (ht : t ≤ n * n) → List StdInstr
  | 0, _ => []
  | t + 1, ht =>
    let i : Fin n := ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
    let j : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
    emitCubicAllEntries n hn t (Nat.le_of_succ_le ht) ++
      emitCubicDotLoop n i j n le_rfl ++
      [.bitOr (tsCellOut n i j) (-1) (-1)]

/-- `2`-register (`Work = {-1, -2}`) `2 n³ + 2 n² + 1`-step `StdInstr` program solving
`IntMatMulProblem` at logarithmic word length `W = Θ(log n)`. -/
def cubicTwoRegWorkspaceProg (n : ℕ) (hn : 0 < n) : List StdInstr :=
  emitCubicAllEntries n hn (n * n) le_rfl ++ [.accept]

/-- **`O(1)`-Workspace Tightness Witness at `γ = 0` (`W = Θ(log n)`, `Work = {-1, -2}`, `t = 2 n³ + 2 n² + 1`)**:
With `Work = {-1, -2}` (`Work.card = 2`), `cubicTwoRegWorkspaceProg n hn` solves nonnegative
`M`-bounded `IntMatMulProblem` under `IntMatMulSolvedByStdWorkspace {-1, -2}` whenever
`2 * (n * M ^ 2 + 1) ≤ 2 ^ W`, matching `uniform_shortWordRAM_bounded_workspace_rpow_lower` up to
`√(log n)`. -/
theorem cubicTwoRegWorkspaceProg_solvesWorkspace {n M W : ℕ} (hn : 0 < n)
    (hW : 2 * (n * M ^ 2 + 1) ≤ 2 ^ W)
    (A B : Fin n → Fin n → Int)
    (hA_nn : ∀ i k, 0 ≤ A i k) (hA_le : ∀ i k, (A i k).toNat ≤ M)
    (hB_nn : ∀ k j, 0 ≤ B k j) (hB_le : ∀ k j, (B k j).toNat ≤ M) :
    IntMatMulSolvedByStdWorkspace ({-1, -2} : Finset Int) A B
      (cubicTwoRegWorkspaceProg n hn) W (2 * n ^ 3 + 2 * n ^ 2 + 1) := by
  let W2 : Finset Int := {-1, -2}
  have hDisj : ∀ a ∈ W2, isMatMulInAddr n a = false ∧ isMatMulOutAddr n a = false := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha2
    · exact ⟨by unfold isMatMulInAddr; simp, by unfold isMatMulOutAddr; simp; omega⟩
    · have ha_eq : a = -2 := Finset.mem_singleton.mp ha2
      subst ha_eq
      exact ⟨by unfold isMatMulInAddr; simp, by unfold isMatMulOutAddr; simp; omega⟩
  let outUpTo (t : ℕ) : Finset Int :=
    (Finset.range t).map
      ⟨fun idx : ℕ => (((1 + 2 * (n * n) + idx : ℕ) : Int)),
       fun (a : ℕ) (b : ℕ)
         (h : (((1 + 2 * (n * n) + a : ℕ) : Int)) = (((1 + 2 * (n * n) + b : ℕ) : Int))) => by
           omega⟩
  have hDotChk : ∀ (i j : Fin n) (k : ℕ) (hk : k ≤ n) (w : Finset Int),
      checkDirectWorkspaceList W2 n (emitCubicDotLoop n i j k hk) w = some w ∧
      (emitCubicDotLoop n i j k hk).length = 2 * k + 1 := by
    intro i j k hk w
    induction k with
    | zero =>
      exact ⟨by simp [emitCubicDotLoop, checkDirectWorkspaceList, checkDirectWorkspaceInstr, W2], rfl⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨hchk_k, hlen_k⟩
      refine ⟨?_, by simp [emitCubicDotLoop, hlen_k]; ring⟩
      simp only [emitCubicDotLoop, checkDirectWorkspaceList_append, hchk_k, Option.bind_some]
      have hA_ok : isMatMulOutAddr n (tsCellA n i ⟨k, hk⟩) = false := by
        unfold tsCellA isMatMulOutAddr
        have : i.1 * n + k < n * n := by
          calc i.1 * n + k < i.1 * n + n := Nat.add_lt_add_left hk _
            _ = (i.1 + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n i.2
        simp; omega
      have hB_ok : isMatMulOutAddr n (tsCellB n ⟨k, hk⟩ j) = false := by
        unfold tsCellB isMatMulOutAddr
        have : k * n + j.1 < n * n := by
          calc k * n + j.1 < k * n + n := Nat.add_lt_add_left j.2 _
            _ = (k + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n hk
        simp; omega
      have hm1_ok : isMatMulOutAddr n (-1) = false := by unfold isMatMulOutAddr; simp; omega
      have hm2_ok : isMatMulOutAddr n (-2) = false := by unfold isMatMulOutAddr; simp; omega
      have hm1_W : (-1 : Int) ∈ W2 := by simp [W2]
      have hm2_W : (-2 : Int) ∈ W2 := by simp [W2]
      simp only [checkDirectWorkspaceList, checkDirectWorkspaceInstr,
        hA_ok, hB_ok, hm1_ok, hm2_ok,
        Bool.not_false, Bool.and_self, ↓reduceIte, hm1_W, hm2_W]
  have hAllChk : ∀ (t : ℕ) (ht : t ≤ n * n),
      checkDirectWorkspaceList W2 n (emitCubicAllEntries n hn t ht) ∅ = some (outUpTo t) ∧
      (emitCubicAllEntries n hn t ht).length = t * (2 * n + 2) := by
    intro t ht
    induction t with
    | zero => exact ⟨rfl, by simp [emitCubicAllEntries]⟩
    | succ t ih =>
      rcases ih (Nat.le_of_succ_le ht) with ⟨hchk_t, hlen_t⟩
      rcases hDotChk ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩ ⟨t % n, Nat.mod_lt t hn⟩
        n le_rfl (outUpTo t) with ⟨hchk_d, hlen_d⟩
      refine ⟨?_, by simp [emitCubicAllEntries, hlen_t, hlen_d]; ring⟩
      simp only [emitCubicAllEntries, List.append_assoc, checkDirectWorkspaceList_append,
        hchk_t, Option.bind_some, hchk_d]
      have hij_t : (t / n) * n + t % n = t := by rw [Nat.mul_comm _ n, Nat.div_add_mod]
      have hcell_eq : tsCellOut n ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
          ⟨t % n, Nat.mod_lt t hn⟩ = (((1 + 2 * (n * n) + t : ℕ) : Int)) := by
        unfold tsCellOut; dsimp only; rw [hij_t]
      have hm1_ok : isMatMulOutAddr n (-1) = false := by unfold isMatMulOutAddr; simp; omega
      have hout_notW : (((1 + 2 * (n * n) + t : ℕ) : Int)) ∉ W2 := by simp [W2]; omega
      have hout_isO : isMatMulOutAddr n (((1 + 2 * (n * n) + t : ℕ) : Int)) = true := by
        unfold isMatMulOutAddr; simp; omega
      have hout_fresh : (((1 + 2 * (n * n) + t : ℕ) : Int)) ∉ outUpTo t := by
        intro hm
        rcases Finset.mem_map.mp hm with ⟨idx, hidx, hEq⟩
        have hlt := Finset.mem_range.mp hidx
        change (((1 + 2 * (n * n) + idx : ℕ) : Int)) = (((1 + 2 * (n * n) + t : ℕ) : Int)) at hEq
        omega
      have hins_eq : insert (((1 + 2 * (n * n) + t : ℕ) : Int)) (outUpTo t) = outUpTo (t + 1) := by
        dsimp [outUpTo]; rw [Finset.range_add_one, Finset.map_insert]; rfl
      simp only [checkDirectWorkspaceList, checkDirectWorkspaceInstr,
        hm1_ok, hcell_eq, Bool.not_false, Bool.and_self, ↓reduceIte, hout_notW, hout_isO,
        Bool.true_and, decide_eq_true_eq, hout_fresh, not_false_eq_true, hins_eq]
  rcases hAllChk (n * n) le_rfl with ⟨hchk_all, hlen_all⟩
  have hlen_body : (emitCubicAllEntries n hn (n * n) le_rfl).length + 1 =
      2 * n ^ 3 + 2 * n ^ 2 + 1 := by rw [hlen_all]; ring
  let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))
  have hDotRun : ∀ (i j : Fin n) (m : Int → BitVec W),
      (∀ c : Int, 0 ≤ c → c < ((1 + 2 * (n * n) : ℕ) : Int) → m c = m₀ c) →
      ∀ (k : ℕ) (hk : k ≤ n),
      ∃ m' : Int → BitVec W,
        runStraightLine (emitCubicDotLoop n i j k hk) m = some m' ∧
        m' (-1) = BitVec.ofInt W
          (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 < k), A i u * B u j) ∧
        (∀ c : Int, 0 ≤ c → m' c = m c) := by
    intro i j m hm_in k hk
    induction k with
    | zero =>
      refine ⟨fun x => if x = -1 then BitVec.ofNat W 0 else m x, rfl, ?_, fun c hc => ?_⟩
      · have hemp : (Finset.univ.filter fun u : Fin n => u.1 < 0) = ∅ := by
          refine Finset.ext fun u => ?_; simp
        rw [hemp, Finset.sum_empty]; simp
      · have hne : c ≠ -1 := by omega
        simp [hne]
    | succ k ih =>
      obtain ⟨m₁, hrun₁, hm₁_acc, hm₁_pres⟩ := ih (Nat.le_of_succ_le hk)
      simp only [emitCubicDotLoop, runStraightLine_append, hrun₁, Option.bind_some]
      let kFin : Fin n := ⟨k, hk⟩
      have hltA : i.1 * n + k < n * n := by
        calc i.1 * n + k < i.1 * n + n := Nat.add_lt_add_left hk _
          _ = (i.1 + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n i.2
      have hA_cell : m₁ (tsCellA n i kFin) = BitVec.ofInt W (A i kFin) := by
        rw [hm₁_pres _ (by unfold tsCellA; omega),
          hm_in _ (by unfold tsCellA; omega) (by unfold tsCellA; dsimp [kFin]; omega)]
        dsimp [m₀, IntMatMulProblem]
        unfold loadWords tsCellA
        have hnn : ¬ (((1 + (i.1 * n + k) : ℕ) : Int) < 0) := by omega
        simp only [kFin, hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
        rw [show 1 + (i.1 * n + k) = (i.1 * n + k) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_left (by rw [length_rowByRow_sq]; exact hltA),
          getElem?_rowByRow_local A i ⟨k, hk⟩]
        rfl
      have hltB : k * n + j.1 < n * n := by
        calc k * n + j.1 < k * n + n := Nat.add_lt_add_left j.2 _
          _ = (k + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hk
      have hB_cell : m₁ (tsCellB n kFin j) = BitVec.ofInt W (B kFin j) := by
        rw [hm₁_pres _ (by unfold tsCellB; omega),
          hm_in _ (by unfold tsCellB; omega) (by unfold tsCellB; dsimp [kFin]; omega)]
        dsimp [m₀, IntMatMulProblem]
        unfold loadWords tsCellB
        have hnn : ¬ (((1 + n * n + (k * n + j.1) : ℕ) : Int) < 0) := by omega
        simp only [kFin, hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
        rw [show 1 + n * n + (k * n + j.1) = (n * n + (k * n + j.1)) + 1 by omega,
          List.getElem?_cons_succ,
          List.getElem?_append_right (by rw [length_rowByRow_sq]; omega)]
        have hsub : n * n + (k * n + j.1) - (rowByRow A).length = k * n + j.1 := by
          rw [length_rowByRow_sq]; omega
        rw [hsub, getElem?_rowByRow_local B ⟨k, hk⟩ j]
        rfl
      refine ⟨_, rfl, ?_, fun c hc => ?_⟩
      · dsimp only [runStraightLine, stepStraightLine]
        dsimp only [kFin] at hA_cell hB_cell
        simp only [↓reduceIte, show (-1 : Int) ≠ -2 by decide, hm₁_acc, hA_cell, hB_cell]
        rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add]
        congr 1
        have hfilt : (Finset.univ.filter fun u : Fin n => u.1 < k + 1) =
            insert kFin (Finset.univ.filter fun u : Fin n => u.1 < k) := by
          refine Finset.ext fun u => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, kFin]; omega
        have hnotMem : kFin ∉ (Finset.univ.filter fun u : Fin n => u.1 < k) := by simp [kFin]
        rw [hfilt, Finset.sum_insert hnotMem, add_comm]
      · dsimp only [runStraightLine, stepStraightLine]
        have h1 : c ≠ -1 := by omega
        have h2 : c ≠ -2 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact hm₁_pres c hc
  have hAllRun : ∀ (t : ℕ) (ht : t ≤ n * n),
      ∃ m' : Int → BitVec W,
        runStraightLine (emitCubicAllEntries n hn t ht) m₀ = some m' ∧
        (∀ c : Int, 0 ≤ c → c < ((1 + 2 * (n * n) : ℕ) : Int) → m' c = m₀ c) ∧
        (∀ (i j : Fin n), i.1 * n + j.1 < t →
          m' (tsCellOut n i j) = BitVec.ofInt W (∑ u : Fin n, A i u * B u j)) := by
    intro t ht
    induction t with
    | zero => exact ⟨m₀, rfl, fun _ _ _ => rfl, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      obtain ⟨m₁, hrun₁, hm₁_in, hm₁_out⟩ := ih (Nat.le_of_succ_le ht)
      let i₀ : Fin n := ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
      let j₀ : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
      obtain ⟨m₂, hrun₂, hm₂_acc, hm₂_pres⟩ := hDotRun i₀ j₀ m₁ hm₁_in n le_rfl
      dsimp only [i₀, j₀] at hrun₂
      simp only [emitCubicAllEntries, List.append_assoc, runStraightLine_append,
        hrun₁, Option.bind_some, hrun₂]
      have ht_eq : i₀.1 * n + j₀.1 = t := by
        change (t / n) * n + t % n = t; rw [Nat.mul_comm _ n, Nat.div_add_mod]
      refine ⟨_, rfl, fun c hc0 hclt => ?_, fun i j hij => ?_⟩
      · have hne : c ≠ tsCellOut n i₀ j₀ := by unfold tsCellOut; omega
        change (if c = tsCellOut n i₀ j₀ then _ else m₂ c) = m₀ c
        simp only [hne, ↓reduceIte]
        exact (hm₂_pres c hc0).trans (hm₁_in c hc0 hclt)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
        · have hne_val : i.1 * n + j.1 ≠ i₀.1 * n + j₀.1 := by omega
          have hne_cell : tsCellOut n i j ≠ tsCellOut n i₀ j₀ := by unfold tsCellOut; omega
          change (if tsCellOut n i j = tsCellOut n i₀ j₀ then _ else m₂ (tsCellOut n i j)) = _
          simp only [hne_cell, ↓reduceIte]
          rw [hm₂_pres _ (by unfold tsCellOut; omega)]
          exact hm₁_out i j hlt
        · have hij_eq : i.1 * n + j.1 = i₀.1 * n + j₀.1 := heq.trans ht_eq.symm
          have hi_eq : i = i₀ := Fin.ext (by
            have hd1 : (i.1 * n + j.1) / n = i.1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]
            have hd2 : (i₀.1 * n + j₀.1) / n = i₀.1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_zero_iff.mpr (Or.inr j₀.2), add_zero]
            rw [← hd1, hij_eq, hd2])
          have hj_eq : j = j₀ := Fin.ext (by subst hi_eq; omega)
          subst hi_eq hj_eq
          change (if tsCellOut n i₀ j₀ = tsCellOut n i₀ j₀ then m₂ (-1) ||| m₂ (-1) else _) = _
          simp only [↓reduceIte, BitVec.or_self, hm₂_acc]
          congr 1
          have huniv : (Finset.univ.filter fun u : Fin n => u.1 < n) = Finset.univ := by
            refine Finset.ext fun u => ?_; simp
          rw [huniv]
  obtain ⟨m_f, hrun_all, _, hout_all⟩ := hAllRun (n * n) le_rfl
  rw [← hlen_body]
  refine solvedByStd_upgrade_workspace W2 hDisj (emitCubicAllEntries n hn (n * n) le_rfl)
    hchk_all A B ⟨true, m_f, execStd_straightLine_accept _ m₀ m_f hrun_all,
      ⟨fun _ => trivial, fun _ => rfl⟩, fun i j => ?_⟩
  have hij_lt : i.1 * n + j.1 < n * n := by
    calc i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n i.2
  have hin_len : (IntMatMulProblem.input (A, B)).length = 2 * (n * n) := by
    dsimp [IntMatMulProblem]
    rw [List.length_append, length_rowByRow_sq, length_rowByRow_sq, two_mul]
  dsimp only
  rw [hin_len]
  change (m_f (tsCellOut n i j)).toInt = _
  rw [hout_all i j hij_lt]
  apply toInt_ofInt_of_two_mul_le
  have hsum_nn : 0 ≤ ∑ k : Fin n, A i k * B k j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hA_nn i k) (hB_nn k j)
  have hsum_le : (∑ k : Fin n, A i k * B k j).natAbs ≤ n * M ^ 2 := by
    have h1 : ∀ k : Fin n, A i k ≤ (M : Int) := fun k => by
      have := hA_le i k; have := Int.toNat_of_nonneg (hA_nn i k); omega
    have h2 : ∀ k : Fin n, B k j ≤ (M : Int) := fun k => by
      have := hB_le k j; have := Int.toNat_of_nonneg (hB_nn k j); omega
    have h3 : ∑ k : Fin n, A i k * B k j ≤ ∑ _k : Fin n, ((M : Int) * (M : Int)) :=
      Finset.sum_le_sum fun k _ => mul_le_mul (h1 k) (h2 k) (hB_nn k j) (by positivity)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have hcast : ((n * M ^ 2 : ℕ) : Int) = (n : Int) * ((M : Int) * (M : Int)) := by
      push_cast; ring
    omega
  omega

end TruthMines.BitLevelMatrixMultiplication
