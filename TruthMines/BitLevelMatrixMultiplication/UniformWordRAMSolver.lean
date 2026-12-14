import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import TruthMines.BitLevelMatrixMultiplication.UniformAndShortWordRAM

/-!
# Fixed Uniform Word-RAM Solvers at Logarithmic (`O(n³)`) and Linear (`O(n²)`) Word Length

This module constructs **single fixed uniform programs** (independent of matrix dimension `n` and
word length `W`, reading `n = mem[0]` at runtime) solving **full signed** `IntMatMulProblem`:

1. **`uniformCubicMatMulProg : List Instr` (`intMatMulProblem_solvedInTime_three`,
   `uniformCubicMatMulProg_solves_at_six_log`)**:
   A single fixed 37-instruction minimal-arithmetic `List Instr` program solving signed `n × n`
   integer matrix multiplication for all `n : ℕ` (including `n = 0, 1` and arbitrary negative
   entries `|A_{i,k}|, |B_{k,j}| ≤ n^κ`) in `O(n³)` steps (`BigO T 3`) at logarithmic word length
   `W ≥ (2 κ + 4) * (Nat.log2 n + 1)` — and at `W ≥ 6 * (Nat.log2 n + 1)` when `|A_{i,k}|, |B_{k,j}| ≤ n`.
   This establishes the uniform `O(n^3)` logarithmic-word baseline right down to `γ = 0`.

2. **`Problem.SolvedInTimeLinearWordStd` & `uniformQuadraticMatMulProg (κ : ℕ) : List StdInstr`
   (`intMatMulProblem_solvedInTimeLinearWordStd_two`)**:
   Defines uniform linear-word `StdInstr` solvability (`W ≥ b * n * (Nat.log2 n + 1)`) and proves
   `IntMatMulProblem.SolvedInTimeLinearWordStd 2`: for every polynomial input bound `κ : ℕ`, a
   single fixed finite `List StdInstr` program `uniformQuadraticMatMulProg κ` computes runtime bit
   parameters `(L, M = 2^{κ L}, S = (2 κ + 1) L + 3)`, packs shifted unsigned rows and columns
   `(A_{i,k} + M)` and `(B_{k,j} + M)` via indirect `.store`/`.load`, extracts all `n²` inner
   products via 1D Kronecker word multiplications, and unshifts signed two's-complement outputs in
   `O(n²)` steps (`BigO T 2`).
-/

set_option autoImplicit false

namespace TruthMines.BitLevelMatrixMultiplication

open scoped BigOperators
open TruthMines.Core.ComputationalModels.WordRAM

/-! ## Uniform Linear-Word `StdInstr` Solvability & Two's-Complement Helpers -/

/-- Uniform linear-word (`W ≥ b * n * (Nat.log2 n + 1)`) solvability on the standard
transdichotomous `StdInstr` Word RAM in polynomial time `O(n^r)` (the linear-word `StdInstr`
counterpart of `Problem.SolvedInTime`). -/
def _root_.TruthMines.Core.ComputationalModels.WordRAM.Problem.SolvedInTimeLinearWordStd
    (Q : Problem) (r : Rat) : Prop :=
  ∀ κ : Nat, ∃ (P : List StdInstr) (b : Nat) (T : Nat → Nat), BigO T r ∧
    ∀ (n : Nat) (x : Q.Instance n),
      (∀ a ∈ Q.input x, a.natAbs ≤ n ^ κ) →
      ∀ W ≥ b * n * (Nat.log2 n + 1), Q.SolvedByStd x P W (T n)

lemma bitvec_ofInt_sub (W : ℕ) (x y : Int) :
    BitVec.ofInt W (x - y) = BitVec.ofInt W x - BitVec.ofInt W y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← BitVec.ofInt_add, sub_add_cancel]

lemma toInt_ofInt_of_two_mul_le {W : ℕ} {z : Int}
    (h : 2 * (z.natAbs + 1) ≤ 2 ^ W) :
    (BitVec.ofInt W z).toInt = z := by
  have hW : 0 < W := by
    rcases Nat.eq_zero_or_pos W with rfl | hpos
    · simp at h; omega
    · exact hpos
  have h2W : 2 ^ W = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hW, pow_succ, mul_comm]
  have habs_lt : z.natAbs < 2 ^ (W - 1) := by omega
  have hcast : (z.natAbs : Int) < (2 : Int) ^ (W - 1) := by exact_mod_cast habs_lt
  exact BitVec.toInt_ofInt_eq_self hW (by omega) (by omega)

/-! ## Compositional Counted-Loop Combinator (`0 .. N - 1`) -/

/-- Minimal-ISA counted loop executing `body` for `rIdx = 0, 1, …, N - 1` (`N ≥ 1`), starting at
`pc = startPc`. -/
def countedLoopInstr (rIdx rOne rBound rCond : Int) (startPc : ℕ)
    (body : List Instr) : List Instr :=
  [.sub rIdx rOne rOne] ++ body ++
    [.add rIdx rIdx rOne, .sub rCond rIdx rBound, .bltz rCond (startPc + 1)]

/-- Standard-ISA counted loop executing `body` for `rIdx = 0, 1, …, N - 1` (`N ≥ 1`), starting at
`pc = startPc`. -/
def countedLoopStd (rIdx rOne rBound rCond : Int) (startPc : ℕ)
    (body : List StdInstr) : List StdInstr :=
  [.sub rIdx rOne rOne] ++ body ++
    [.add rIdx rIdx rOne, .sub rCond rIdx rBound, .bltz rCond (startPc + 1)]

lemma countedLoopInstr_map_toStd (rIdx rOne rBound rCond : Int) (startPc : ℕ)
    (body : List Instr) :
    (countedLoopInstr rIdx rOne rBound rCond startPc body).map Instr.toStd =
      countedLoopStd rIdx rOne rBound rCond startPc (body.map Instr.toStd) := by
  simp [countedLoopInstr, countedLoopStd, Instr.toStd]

@[simp]
lemma length_countedLoopStd (rIdx rOne rBound rCond : Int) (startPc : ℕ)
    (body : List StdInstr) :
    (countedLoopStd rIdx rOne rBound rCond startPc body).length = body.length + 4 := by
  simp [countedLoopStd]

@[simp]
lemma length_countedLoopInstr (rIdx rOne rBound rCond : Int) (startPc : ℕ)
    (body : List Instr) :
    (countedLoopInstr rIdx rOne rBound rCond startPc body).length = body.length + 4 := by
  simp [countedLoopInstr]

/-- Compositional execution theorem for `countedLoopStd` (applicable to nested loops as well as
straight-line bodies): if `Inv 0` holds after `rIdx := 0` and each iteration `idx < N` advances
`body` in `t_body` steps from `Inv idx` to a state satisfying `Inv (idx + 1)` after updating
`rIdx` and `rCond`, then `countedLoopStd` advances `pc` across the entire loop in
`1 + N * (t_body + 3)` steps (`N ≥ 1`, `2 * (N + 1) ≤ 2 ^ W`). -/
theorem execStd_counted_loop {W : ℕ}
    (P₀ body P₂ : List StdInstr)
    (rIdx rOne rBound rCond : Int)
    (h_ne1 : rCond ≠ rIdx) (h_ne2 : rCond ≠ rOne) (h_ne3 : rCond ≠ rBound)
    (h_ne4 : rIdx ≠ rOne) (h_ne5 : rIdx ≠ rBound)
    {N t_body : ℕ} (hN_pos : 0 < N) (hNW : 2 * (N + 1) ≤ 2 ^ W)
    (Inv : ℕ → (Int → BitVec W) → Prop)
    (hInv_regs : ∀ (idx : ℕ) (m : Int → BitVec W), idx ≤ N → Inv idx m →
      m rIdx = BitVec.ofInt W (idx : Int) ∧
      m rOne = BitVec.ofInt W 1 ∧
      m rBound = BitVec.ofInt W (N : Int))
    (hBody : ∀ (idx : ℕ) (m : Int → BitVec W), idx < N → Inv idx m →
      ∃ m_b : Int → BitVec W,
        (∀ t_rem : ℕ,
          execStd (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
            (t_body + t_rem) (P₀.length + 1) m =
          execStd (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
            t_rem (P₀.length + 1 + body.length) m_b) ∧
        m_b rIdx = BitVec.ofInt W (idx : Int) ∧
        m_b rOne = BitVec.ofInt W 1 ∧
        m_b rBound = BitVec.ofInt W (N : Int) ∧
        Inv (idx + 1)
          (fun x =>
            if x = rCond then BitVec.ofInt W (((idx + 1 : ℕ) : Int) - (N : Int))
            else if x = rIdx then BitVec.ofInt W ((idx + 1 : ℕ) : Int)
            else m_b x))
    (m_init : Int → BitVec W)
    (_hInit_one : m_init rOne = BitVec.ofInt W 1)
    (hInit_inv : Inv 0 (fun x => if x = rIdx then BitVec.ofInt W 0 else m_init x)) :
    ∃ m_end : Int → BitVec W,
      Inv N m_end ∧
      ∀ t_after : ℕ,
        execStd (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
          ((1 + N * (t_body + 3)) + t_after) P₀.length m_init =
        execStd (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
          t_after (P₀.length + (body.length + 4)) m_end := by
  let L := countedLoopStd rIdx rOne rBound rCond P₀.length body
  let P := P₀ ++ L ++ P₂
  -- Helper lookup lemmas inside `P`.
  have hget0 : P.getD P₀.length .reject = .sub rIdx rOne rOne := by
    dsimp [P, L, countedLoopStd]
    simp only [List.append_assoc, List.cons_append]
    simp [List.getD_eq_getElem?_getD]
  have hget_add : P.getD (P₀.length + 1 + body.length) .reject = .add rIdx rIdx rOne := by
    have hsplit : P = (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body) ++
        ([StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound,
          StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen : (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body).length =
        P₀.length + 1 + body.length := by
      simp; omega
    rw [hsplit, ← hlen]
    simp [List.getD_eq_getElem?_getD]
  have hget_sub : P.getD (P₀.length + 1 + body.length + 1) .reject = .sub rCond rIdx rBound := by
    have hsplit : P = (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
          [StdInstr.add rIdx rIdx rOne]) ++
        ([StdInstr.sub rCond rIdx rBound, StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen : (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
        [StdInstr.add rIdx rIdx rOne]).length = P₀.length + 1 + body.length + 1 := by
      simp; omega
    rw [hsplit, ← hlen]
    simp [List.getD_eq_getElem?_getD]
  have hget_bltz : P.getD (P₀.length + 1 + body.length + 2) .reject =
      .bltz rCond (P₀.length + 1) := by
    have hsplit : P =
        (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
          [StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound]) ++
        ([StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen :
        (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
          [StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound]).length =
        P₀.length + 1 + body.length + 2 := by
      simp; omega
    rw [hsplit, ← hlen]
    simp [List.getD_eq_getElem?_getD]
  -- Prove iteration stepping from `idx = N - rem` (`1 ≤ rem ≤ N`).
  have hiter : ∀ (rem : ℕ), 1 ≤ rem → rem ≤ N →
      ∀ (m : Int → BitVec W), Inv (N - rem) m →
      ∃ m_end : Int → BitVec W,
        Inv N m_end ∧
        ∀ t_after : ℕ,
          execStd P (rem * (t_body + 3) + t_after) (P₀.length + 1) m =
            execStd P t_after (P₀.length + (body.length + 4)) m_end := by
    intro rem
    induction rem with
    | zero => intro h1; omega
    | succ rem' ih =>
      intro _ hrem_le m hinv
      set idx := N - (rem' + 1)
      have hidx_lt : idx < N := by omega
      obtain ⟨m_b, hrun_b, hb_idx, hb_one, hb_bnd, hinv_next⟩ := hBody idx m hidx_lt hinv
      let m₁ : Int → BitVec W := fun x =>
        if x = rIdx then m_b rIdx + m_b rOne else m_b x
      let m₂ : Int → BitVec W := fun x =>
        if x = rCond then m₁ rIdx - m₁ rBound else m₁ x
      have hm₂_eq : m₂ = (fun x =>
          if x = rCond then BitVec.ofInt W (((idx + 1 : ℕ) : Int) - (N : Int))
          else if x = rIdx then BitVec.ofInt W ((idx + 1 : ℕ) : Int)
          else m_b x) := by
        funext x
        dsimp [m₂, m₁]
        by_cases hc : x = rCond
        · subst hc
          simp only [↓reduceIte, h_ne5.symm]
          rw [hb_idx, hb_one, hb_bnd, ← BitVec.ofInt_add, ← bitvec_ofInt_sub]
        · simp only [hc, ↓reduceIte]
          by_cases hi : x = rIdx
          · subst hi
            simp only [↓reduceIte, hb_idx, hb_one, ← BitVec.ofInt_add]
          · simp [hi]
      have hinv₂ : Inv (idx + 1) m₂ := hm₂_eq ▸ hinv_next
      have hcond_toInt : (m₂ rCond).toInt = ((idx + 1 : ℕ) : Int) - (N : Int) := by
        rw [hm₂_eq]
        simp only [↓reduceIte]
        apply toInt_ofInt_of_two_mul_le
        have : (((idx + 1 : ℕ) : Int) - (N : Int)).natAbs ≤ N := by omega
        omega
      have hstep_footer : ∀ t_rest : ℕ,
          execStd P ((t_body + 3) + t_rest) (P₀.length + 1) m =
            execStd P t_rest
              (if ((idx + 1 : ℕ) : Int) - (N : Int) < 0 then P₀.length + 1
               else P₀.length + (body.length + 4)) m₂ := by
        intro t_rest
        have ht_eq : (t_body + 3) + t_rest = t_body + (t_rest + 1 + 1 + 1) := by omega
        rw [ht_eq]
        change execStd (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂) _ _ _ = _
        rw [hrun_b (t_rest + 1 + 1 + 1)]
        change execStd P (t_rest + 1 + 1 + 1) (P₀.length + 1 + body.length) m_b = _
        rw [execStd, hget_add]
        change execStd P (t_rest + 1 + 1) (P₀.length + 1 + body.length + 1) m₁ = _
        rw [execStd, hget_sub]
        change execStd P (t_rest + 1) (P₀.length + 1 + body.length + 2) m₂ = _
        rw [execStd, hget_bltz]
        dsimp only
        rw [hcond_toInt]
        have hpc_end : P₀.length + 1 + body.length + 2 + 1 = P₀.length + (body.length + 4) := by
          omega
        rw [hpc_end]
      rcases Nat.eq_zero_or_pos rem' with rfl | hrem'_pos
      · -- Last iteration: `idx + 1 = N`, loop exits.
        have hidx_end : idx + 1 = N := by dsimp [idx]; omega
        refine ⟨m₂, hidx_end ▸ hinv₂, fun t_after => ?_⟩
        rw [Nat.one_mul, hstep_footer t_after, hidx_end, sub_self]
        simp
      · -- `rem' ≥ 1`: `idx + 1 = N - rem' < N`, loop jumps back to `P₀.length + 1`.
        have hidx_mid : idx + 1 = N - rem' := by dsimp [idx]; omega
        have hneg : ((idx + 1 : ℕ) : Int) - (N : Int) < 0 := by omega
        obtain ⟨m_end, hinv_end, hih⟩ :=
          ih hrem'_pos (Nat.le_of_succ_le hrem_le) m₂ (hidx_mid ▸ hinv₂)
        refine ⟨m_end, hinv_end, fun t_after => ?_⟩
        have ht_split : (rem' + 1) * (t_body + 3) + t_after =
            (t_body + 3) + (rem' * (t_body + 3) + t_after) := by ring
        rw [ht_split, hstep_footer]
        simp only [eq_true hneg, ↓reduceIte]
        exact hih t_after
  -- Execute initial `.sub rIdx rOne rOne` at `pc = P₀.length`, then run `N` iterations.
  let m₀' : Int → BitVec W := fun x => if x = rIdx then m_init rOne - m_init rOne else m_init x
  have hm₀'_eq : m₀' = (fun x => if x = rIdx then BitVec.ofInt W 0 else m_init x) := by
    funext x; dsimp [m₀']; rw [BitVec.sub_self]
  obtain ⟨m_end, hinv_end, hall⟩ :=
    hiter N hN_pos le_rfl m₀' (by rw [Nat.sub_self, hm₀'_eq]; exact hInit_inv)
  refine ⟨m_end, hinv_end, fun t_after => ?_⟩
  have ht_first : (1 + N * (t_body + 3)) + t_after = (N * (t_body + 3) + t_after) + 1 := by
    omega
  change execStd P ((1 + N * (t_body + 3)) + t_after) P₀.length m_init = _
  rw [ht_first, execStd, hget0]
  exact hall t_after

/-! ## Section 1: Fixed Uniform `O(n³)` Minimal-ISA Solver (`uniformCubicMatMulProg : List Instr`) -/

private def cZero : Int := -1
private def cOne : Int := -2
private def cN : Int := -3
private def cN2 : Int := -4
private def cBaseB : Int := -5
private def cBaseOut : Int := -6
private def cCond : Int := -7
private def cI : Int := -8
private def cJ : Int := -9
private def cK : Int := -10
private def cAcc : Int := -11
private def cAddr : Int := -12
private def cValA : Int := -13
private def cValB : Int := -14
private def cProd : Int := -15

local macro "c_omega" : tactic =>
  `(tactic| (
    dsimp only [cZero, cOne, cN, cN2, cBaseB, cBaseOut, cCond, cI, cJ, cK, cAcc, cAddr, cValA, cValB, cProd] at *
    omega))

private def cubicInit : List Instr :=
  [.one cOne,
   .sub cZero cOne cOne,
   .load cN cZero,
   .sub cCond cZero cN,
   .bltz cCond 6,
   .accept,
   .mul cN2 cN cN,
   .add cBaseB cOne cN2,
   .add cBaseOut cBaseB cN2]

private def cubicInnerBody : List Instr :=
  [.mul cAddr cI cN,
   .add cAddr cAddr cK,
   .add cAddr cOne cAddr,
   .load cValA cAddr,
   .mul cAddr cK cN,
   .add cAddr cAddr cJ,
   .add cAddr cBaseB cAddr,
   .load cValB cAddr,
   .mul cProd cValA cValB,
   .add cAcc cAcc cProd]

private def cubicStoreOut : List Instr :=
  [.mul cAddr cI cN,
   .add cAddr cAddr cJ,
   .add cAddr cBaseOut cAddr,
   .store cAddr cAcc]

private def cubicMidBody : List Instr :=
  [.sub cAcc cOne cOne] ++
    countedLoopInstr cK cOne cN cCond 12 cubicInnerBody ++
    cubicStoreOut

/-- **Single Fixed Uniform Minimal-ISA Matrix-Multiplication Program (`37` `Instr` instructions)**:
Independent of `n`, `κ`, and `W`; reads `n = mem[0]` and computes signed `n × n` integer matrix
multiplication into cells `1 + 2 n² .. 3 n²`. -/
def uniformCubicMatMulProg : List Instr :=
  cubicInit ++
    countedLoopInstr cI cOne cN cCond 9
      (countedLoopInstr cJ cOne cN cCond 10 cubicMidBody) ++
    [.accept]

/-- Step bound `10 + 4 n + 9 n² + 13 n³` for `uniformCubicMatMulProg`. -/
def uniformCubicTime (n : ℕ) : ℕ :=
  10 + 4 * n + 9 * n ^ 2 + 13 * n ^ 3

theorem bigO_uniformCubicTime : BigO uniformCubicTime 3 := by
  refine ⟨30, fun n hn => ?_⟩
  change (uniformCubicTime n) ^ (1 : ℕ) ≤ 30 * n ^ 3
  rw [pow_one]
  unfold uniformCubicTime
  nlinarith [sq_nonneg n]

private lemma loadWords_input_A {W n : ℕ} (A B : Fin n → Fin n → Int) (i k : Fin n) :
    loadWords W ((n : Int) :: (rowByRow A ++ rowByRow B))
        (((1 + (i.1 * n + k.1) : ℕ) : Int)) =
      BitVec.ofInt W (A i k) := by
  unfold loadWords
  have hnn : ¬ (((1 + (i.1 * n + k.1) : ℕ) : Int) < 0) := by omega
  simp only [hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
  have hidx : 1 + (i.1 * n + k.1) = (i.1 * n + k.1) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ]
  have hlt : i.1 * n + k.1 < (rowByRow A).length := by
    have hlen : (rowByRow A).length = n * n := by
      unfold rowByRow rowByRowRect
      have hg : ∀ (m : ℕ) (F : Fin m → Fin n → Int),
          ((List.ofFn fun u : Fin m => List.ofFn fun v : Fin n => F u v).flatten).length = m * n := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro F; rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
            ih (fun a b => F a.succ b), Nat.succ_mul, add_comm]
      exact hg n A
    rw [hlen]
    have hi : i.1 + 1 ≤ n := i.2
    have hk : k.1 < n := k.2
    nlinarith
  rw [List.getElem?_append_left hlt]
  have hget : (rowByRow A)[i.1 * n + k.1]? = some (A i k) := by
    unfold rowByRow rowByRowRect
    have hg : ∀ {m : ℕ} (F : Fin m → Fin n → Int) (u : Fin m) (v : Fin n),
        ((List.ofFn fun a : Fin m => List.ofFn fun b : Fin n => F a b).flatten)[u.1 * n + v.1]? =
          some (F u v) := by
      intro m; induction m with
      | zero => intro _ u _; exact u.elim0
      | succ m ih =>
        intro F u v; rw [List.ofFn_succ, List.flatten_cons]
        refine Fin.cases ?_ ?_ u
        · simp only [Fin.val_zero, zero_mul, zero_add]
          rw [List.getElem?_append_left (by simp [v.2])]; simp [v.2]
        · intro u'
          have hge : (List.ofFn fun b : Fin n => F 0 b).length ≤ u'.1 * n + n + v.1 := by
            simp; omega
          have hidx2 : (u'.succ).1 * n + v.1 = u'.1 * n + n + v.1 := by
            simp [Fin.val_succ, Nat.succ_mul]
          rw [hidx2, List.getElem?_append_right hge]
          have hsub : u'.1 * n + n + v.1 - (List.ofFn fun b : Fin n => F 0 b).length =
              u'.1 * n + v.1 := by simp; omega
          rw [hsub]; exact ih (fun a b => F a.succ b) u' v
    exact hg A i k
  rw [hget]
  rfl

private lemma loadWords_input_B {W n : ℕ} (A B : Fin n → Fin n → Int) (k j : Fin n) :
    loadWords W ((n : Int) :: (rowByRow A ++ rowByRow B))
        (((1 + n * n + (k.1 * n + j.1) : ℕ) : Int)) =
      BitVec.ofInt W (B k j) := by
  have hlenA : (rowByRow A).length = n * n := by
    unfold rowByRow rowByRowRect
    have hg : ∀ (m : ℕ) (F : Fin m → Fin n → Int),
        ((List.ofFn fun u : Fin m => List.ofFn fun v : Fin n => F u v).flatten).length = m * n := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro F; rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
          ih (fun a b => F a.succ b), Nat.succ_mul, add_comm]
    exact hg n A
  unfold loadWords
  have hnn : ¬ (((1 + n * n + (k.1 * n + j.1) : ℕ) : Int) < 0) := by omega
  simp only [hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
  have hidx : 1 + n * n + (k.1 * n + j.1) = (n * n + (k.1 * n + j.1)) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ, List.getElem?_append_right (by rw [hlenA]; omega)]
  have hsub : n * n + (k.1 * n + j.1) - (rowByRow A).length = k.1 * n + j.1 := by
    rw [hlenA]; omega
  rw [hsub]
  have hget : (rowByRow B)[k.1 * n + j.1]? = some (B k j) := by
    unfold rowByRow rowByRowRect
    have hg : ∀ {m : ℕ} (F : Fin m → Fin n → Int) (u : Fin m) (v : Fin n),
        ((List.ofFn fun a : Fin m => List.ofFn fun b : Fin n => F a b).flatten)[u.1 * n + v.1]? =
          some (F u v) := by
      intro m; induction m with
      | zero => intro _ u _; exact u.elim0
      | succ m ih =>
        intro F u v; rw [List.ofFn_succ, List.flatten_cons]
        refine Fin.cases ?_ ?_ u
        · simp only [Fin.val_zero, zero_mul, zero_add]
          rw [List.getElem?_append_left (by simp [v.2])]; simp [v.2]
        · intro u'
          have hge : (List.ofFn fun b : Fin n => F 0 b).length ≤ u'.1 * n + n + v.1 := by
            simp; omega
          have hidx2 : (u'.succ).1 * n + v.1 = u'.1 * n + n + v.1 := by
            simp [Fin.val_succ, Nat.succ_mul]
          rw [hidx2, List.getElem?_append_right hge]
          have hsub2 : u'.1 * n + n + v.1 - (List.ofFn fun b : Fin n => F 0 b).length =
              u'.1 * n + v.1 := by simp; omega
          rw [hsub2]; exact ih (fun a b => F a.succ b) u' v
    exact hg B k j
  rw [hget]
  rfl

/-- **Correctness of the Fixed Uniform `O(n³)` Minimal-ISA Solver (`uniformCubicMatMulProg`)**:
Whenever `|A i k| ≤ M`, `|B k j| ≤ M`, `2 * (3 * n ^ 2 + 2) ≤ 2 ^ W`, and
`2 * (n * M ^ 2 + 1) ≤ 2 ^ W`, `uniformCubicMatMulProg` solves signed `IntMatMulProblem` on
`(A, B)` in `uniformCubicTime n = 10 + 4 n + 9 n² + 13 n³` steps. -/
theorem uniformCubicMatMulProg_solves_signed {n M W : ℕ}
    (hAddrW : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W)
    (hValW : 2 * (n * M ^ 2 + 1) ≤ 2 ^ W)
    (A B : Fin n → Fin n → Int)
    (hA : ∀ i k, (A i k).natAbs ≤ M)
    (hB : ∀ k j, (B k j).natAbs ≤ M) :
    IntMatMulProblem.SolvedBy (n := n) (A, B) uniformCubicMatMulProg W (uniformCubicTime n) := by
  let P_std := uniformCubicMatMulProg.map Instr.toStd
  let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))
  have hm₀_zero : m₀ 0 = BitVec.ofInt W (n : Int) := by
    simp [m₀, loadWords]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · -- `n = 0`: `cubicInit` takes the non-branching fallthrough at `pc = 4` to `.accept` at `pc = 5` in `6` steps.
    have h6 : ∃ m_f, execStd P_std 6 0 m₀ = some (true, m_f) := by
      have hz : (BitVec.ofInt W 0).toInt = 0 := toInt_ofInt_of_two_mul_le (by simp; omega)
      have hg0 : P_std.getD 0 .reject = .one cOne := rfl
      have hg1 : P_std.getD 1 .reject = .sub cZero cOne cOne := rfl
      have hg2 : P_std.getD 2 .reject = .load cN cZero := rfl
      have hg3 : P_std.getD 3 .reject = .sub cCond cZero cN := rfl
      have hg4 : P_std.getD 4 .reject = .bltz cCond 6 := rfl
      have hg5 : P_std.getD 5 .reject = .accept := rfl
      let s1 : Int → BitVec W := fun x => if x = cOne then 1 else m₀ x
      let s2 : Int → BitVec W := fun x => if x = cZero then s1 cOne - s1 cOne else s1 x
      let s3 : Int → BitVec W := fun x => if x = cN then s2 (s2 cZero).toInt else s2 x
      let s4 : Int → BitVec W := fun x => if x = cCond then s3 cZero - s3 cN else s3 x
      refine ⟨s4, ?_⟩
      rw [execStd, hg0]
      change execStd P_std 5 1 s1 = _
      rw [execStd, hg1]
      change execStd P_std 4 2 s2 = _
      rw [execStd, hg2]
      change execStd P_std 3 3 s3 = _
      rw [execStd, hg3]
      change execStd P_std 2 4 s4 = _
      rw [execStd, hg4]
      dsimp only
      have hs2_z : s2 cZero = BitVec.ofInt W 0 := by dsimp [s2]; rw [BitVec.sub_self]
      have hs4_c : s4 cCond = BitVec.ofInt W 0 := by
        dsimp [s4, s3]
        simp only [show cZero ≠ cN by decide, ↓reduceIte, hs2_z, hz]
        dsimp [s2, s1]
        simp only [show (0 : Int) ≠ cZero by decide, show (0 : Int) ≠ cOne by decide, ↓reduceIte]
        have hm0' : m₀ 0 = BitVec.ofInt W 0 := hm₀_zero
        rw [hm0']
        simp
      rw [hs4_c, hz]
      simp only [eq_false (by omega : ¬ ((0 : Int) < 0)), ↓reduceIte]
      rw [execStd, hg5]
    rcases h6 with ⟨m_f, hex6⟩
    have hex_full : exec uniformCubicMatMulProg (uniformCubicTime 0) 0 m₀ = some (true, m_f) := by
      rw [← execStd_map_toStd]
      exact execStd_mono P_std (by unfold uniformCubicTime; omega) 0 m₀ hex6
    exact ⟨true, m_f, hex_full, ⟨fun _ => trivial, fun _ => rfl⟩, fun i => i.elim0⟩
  · -- `n ≥ 1`: step through `cubicInit` (`8` steps to `pc = 9`), then 3 nested `countedLoopStd`s!
    have hNW : 2 * (n + 1) ≤ 2 ^ W := by
      have : n + 1 ≤ 3 * n ^ 2 + 2 := by nlinarith
      omega
    have hz_toInt : (BitVec.ofInt W 0).toInt = 0 :=
      toInt_ofInt_of_two_mul_le (by simp; omega)
    have hneg_n_toInt : (BitVec.ofInt W (-(n : Int))).toInt = -(n : Int) := by
      apply toInt_ofInt_of_two_mul_le
      have : (-(n : Int)).natAbs = n := Int.natAbs_neg (n : Int)
      omega
    -- Step `cubicInit` (`8` steps from `pc = 0` to `pc = 9`).
    obtain ⟨m_init9, hinit8, hm9_regs, hm9_mem⟩ :
        ∃ m_init9 : Int → BitVec W,
          (∀ t_rem : ℕ, execStd P_std (8 + t_rem) 0 m₀ = execStd P_std t_rem 9 m_init9) ∧
          (m_init9 cZero = BitVec.ofInt W 0 ∧
           m_init9 cOne = BitVec.ofInt W 1 ∧
           m_init9 cN = BitVec.ofInt W (n : Int) ∧
           m_init9 cN2 = BitVec.ofInt W ((n * n : ℕ) : Int) ∧
           m_init9 cBaseB = BitVec.ofInt W ((1 + n * n : ℕ) : Int) ∧
           m_init9 cBaseOut = BitVec.ofInt W ((1 + 2 * n * n : ℕ) : Int)) ∧
          (∀ a : Int, 0 ≤ a → m_init9 a = m₀ a) := by
      have hg0 : P_std.getD 0 .reject = .one cOne := rfl
      have hg1 : P_std.getD 1 .reject = .sub cZero cOne cOne := rfl
      have hg2 : P_std.getD 2 .reject = .load cN cZero := rfl
      have hg3 : P_std.getD 3 .reject = .sub cCond cZero cN := rfl
      have hg4 : P_std.getD 4 .reject = .bltz cCond 6 := rfl
      have hg6 : P_std.getD 6 .reject = .mul cN2 cN cN := rfl
      have hg7 : P_std.getD 7 .reject = .add cBaseB cOne cN2 := rfl
      have hg8 : P_std.getD 8 .reject = .add cBaseOut cBaseB cN2 := rfl
      let m1 : Int → BitVec W := fun x => if x = cOne then 1 else m₀ x
      let m2 : Int → BitVec W := fun x => if x = cZero then m1 cOne - m1 cOne else m1 x
      let m3 : Int → BitVec W := fun x => if x = cN then m2 (m2 cZero).toInt else m2 x
      let m4 : Int → BitVec W := fun x => if x = cCond then m3 cZero - m3 cN else m3 x
      let m7 : Int → BitVec W := fun x => if x = cN2 then m4 cN * m4 cN else m4 x
      let m8 : Int → BitVec W := fun x => if x = cBaseB then m7 cOne + m7 cN2 else m7 x
      let m9 : Int → BitVec W := fun x => if x = cBaseOut then m8 cBaseB + m8 cN2 else m8 x
      have hm2_z : m2 cZero = BitVec.ofInt W 0 := by
        dsimp [m2]; rw [BitVec.sub_self]
      have hm3_N : m3 cN = BitVec.ofInt W (n : Int) := by
        dsimp [m3]; rw [hm2_z, hz_toInt]
        dsimp [m2, m1]
        simp [show (0 : Int) ≠ cZero by decide, show (0 : Int) ≠ cOne by decide, hm₀_zero]
      have hm4_cond : (m4 cCond).toInt = -(n : Int) := by
        dsimp [m4]
        have h3z : m3 cZero = BitVec.ofInt W 0 := by
          dsimp [m3]; simp [show cZero ≠ cN by decide, hm2_z]
        rw [h3z, hm3_N, ← bitvec_ofInt_sub, zero_sub, hneg_n_toInt]
      refine ⟨m9, fun t_rem => ?_, ?_, ?_⟩
      · have ht : 8 + t_rem = t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
        rw [ht, execStd, hg0]
        change execStd P_std (t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 m1 = _
        rw [execStd, hg1]
        change execStd P_std (t_rem + 1 + 1 + 1 + 1 + 1 + 1) 2 m2 = _
        rw [execStd, hg2]
        change execStd P_std (t_rem + 1 + 1 + 1 + 1 + 1) 3 m3 = _
        rw [execStd, hg3]
        change execStd P_std (t_rem + 1 + 1 + 1 + 1) 4 m4 = _
        rw [execStd, hg4]
        dsimp only
        rw [hm4_cond]
        simp only [eq_true (by omega : -(n : Int) < 0), ↓reduceIte]
        rw [execStd, hg6]
        change execStd P_std (t_rem + 1 + 1) 7 m7 = _
        rw [execStd, hg7]
        change execStd P_std (t_rem + 1) 8 m8 = _
        rw [execStd, hg8]
      · have hm7_N2 : m7 cN2 = BitVec.ofInt W ((n * n : ℕ) : Int) := by
          dsimp [m7, m4]
          simp only [show cN ≠ cCond by decide, ↓reduceIte, hm3_N, ← BitVec.ofInt_mul]
        have hm8_B : m8 cBaseB = BitVec.ofInt W ((1 + n * n : ℕ) : Int) := by
          dsimp [m8]; rw [hm7_N2]
          have h7_1 : m7 cOne = BitVec.ofInt W 1 := by
            dsimp [m7, m4, m3, m2, m1]
            simp only [show cOne ≠ cN2 by decide, show cOne ≠ cCond by decide,
              show cOne ≠ cN by decide, show cOne ≠ cZero by decide, ↓reduceIte]
          rw [h7_1, ← BitVec.ofInt_add]
          congr 1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [m9, m8, m7, m4, m3]
          simp [show cZero ≠ cBaseOut by decide, show cZero ≠ cBaseB by decide,
            show cZero ≠ cN2 by decide, show cZero ≠ cCond by decide,
            show cZero ≠ cN by decide, hm2_z]
        · dsimp [m9, m8, m7, m4, m3, m2, m1]
          simp only [show cOne ≠ cBaseOut by decide, show cOne ≠ cBaseB by decide,
            show cOne ≠ cN2 by decide, show cOne ≠ cCond by decide,
            show cOne ≠ cN by decide, show cOne ≠ cZero by decide, ↓reduceIte]
        · dsimp [m9, m8, m7, m4]
          simp [show cN ≠ cBaseOut by decide, show cN ≠ cBaseB by decide,
            show cN ≠ cN2 by decide, show cN ≠ cCond by decide, hm3_N]
        · dsimp [m9, m8]
          simp [show cN2 ≠ cBaseOut by decide, show cN2 ≠ cBaseB by decide, hm7_N2]
        · dsimp [m9]
          simp [show cBaseB ≠ cBaseOut by decide, hm8_B]
        · dsimp [m9]; rw [hm8_B]
          have h8_N2 : m8 cN2 = BitVec.ofInt W ((n * n : ℕ) : Int) := by
            dsimp [m8]; simp [show cN2 ≠ cBaseB by decide, hm7_N2]
          rw [h8_N2, ← BitVec.ofInt_add]; push_cast; ring_nf
      · intro a ha
        dsimp [m9, m8, m7, m4, m3, m2, m1]
        have h1 : a ≠ cBaseOut := by unfold cBaseOut; omega
        have h2 : a ≠ cBaseB := by unfold cBaseB; omega
        have h3 : a ≠ cN2 := by unfold cN2; omega
        have h4 : a ≠ cCond := by unfold cCond; omega
        have h5 : a ≠ cN := by unfold cN; omega
        have h6 : a ≠ cZero := by unfold cZero; omega
        have h7 : a ≠ cOne := by unfold cOne; omega
        simp [h1, h2, h3, h4, h5, h6, h7]
    -- Invariant shared across the 3 nested loops `(cI, cJ, cK)`.
    let BaseRegs (m : Int → BitVec W) : Prop :=
      m cZero = BitVec.ofInt W 0 ∧
      m cOne = BitVec.ofInt W 1 ∧
      m cN = BitVec.ofInt W (n : Int) ∧
      m cN2 = BitVec.ofInt W ((n * n : ℕ) : Int) ∧
      m cBaseB = BitVec.ofInt W ((1 + n * n : ℕ) : Int) ∧
      m cBaseOut = BitVec.ofInt W ((1 + 2 * n * n : ℕ) : Int) ∧
      (∀ a : Int, 0 ≤ a → a ≤ ((2 * n * n : ℕ) : Int) → m a = m₀ a)
    let outerBodyStd := (countedLoopInstr cJ cOne cN cCond 10 cubicMidBody).map Instr.toStd
    let outerLoopStd := countedLoopStd cI cOne cN cCond 9 outerBodyStd
    have hP_decomp : P_std = cubicInit.map Instr.toStd ++ outerLoopStd ++ [StdInstr.accept] := by
      dsimp [P_std, uniformCubicMatMulProg, outerLoopStd, outerBodyStd]
      simp [countedLoopInstr_map_toStd, Instr.toStd, List.append_assoc]
    have hlen_init : (cubicInit.map Instr.toStd).length = 9 := rfl
    -- Outer invariant at `i ≤ n`: all output cells `(i', j')` with `i' < i` hold `∑_k A_{i',k} B_{k,j'}`.
    let InvI (i : ℕ) (m : Int → BitVec W) : Prop :=
      BaseRegs m ∧
      m cI = BitVec.ofInt W (i : Int) ∧
      ∀ (i' j' : Fin n), i'.1 < i →
        m (((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int)) =
          BitVec.ofInt W (∑ k : Fin n, A i' k * B k j')
    obtain ⟨m_done, hInv_done, hrun_outer⟩ :=
      execStd_counted_loop (cubicInit.map Instr.toStd) outerBodyStd [StdInstr.accept]
        cI cOne cN cCond
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (N := n) (t_body := 1 + n * (9 + 13 * n)) hn_pos hNW InvI
        (fun i m _ hinv => ⟨hinv.2.1, hinv.1.2.1, hinv.1.2.2.1⟩)
        (fun i m_i hi_lt hinv_i => by
          -- Middle loop over `j = 0 .. n - 1` at `pc = 10` (`P₀_J = cubicInit.map toStd ++ [.sub cI cOne cOne]`).
          let P₀_J := cubicInit.map Instr.toStd ++ [StdInstr.sub cI cOne cOne]
          let midBodyStd := cubicMidBody.map Instr.toStd
          let P₂_J := [StdInstr.add cI cI cOne, StdInstr.sub cCond cI cN,
            StdInstr.bltz cCond 10, StdInstr.accept]
          have hP_J :
              cubicInit.map Instr.toStd ++ countedLoopStd cI cOne cN cCond 9 outerBodyStd ++
                [StdInstr.accept] =
              P₀_J ++ countedLoopStd cJ cOne cN cCond P₀_J.length midBodyStd ++ P₂_J := rfl
          let InvJ (j : ℕ) (m : Int → BitVec W) : Prop :=
            BaseRegs m ∧
            m cI = BitVec.ofInt W (i : Int) ∧
            m cJ = BitVec.ofInt W (j : Int) ∧
            (∀ (i' j' : Fin n), i'.1 < i →
              m (((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int)) =
                BitVec.ofInt W (∑ k : Fin n, A i' k * B k j')) ∧
            (∀ (j' : Fin n), j'.1 < j →
              m (((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int)) =
                BitVec.ofInt W (∑ k : Fin n, A ⟨i, hi_lt⟩ k * B k j'))
          obtain ⟨m_j_end, hInv_j_end, hrun_mid⟩ :=
            execStd_counted_loop P₀_J midBodyStd P₂_J
              cJ cOne cN cCond
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (N := n) (t_body := 6 + 13 * n) hn_pos hNW InvJ
              (fun j m _ hinv => ⟨hinv.2.2.1, hinv.1.2.1, hinv.1.2.2.1⟩)
              (fun j m_j hj_lt hinv_j => by
                -- `midBodyStd`: `[.sub cAcc cOne cOne]` (`pc = 11`), inner loop `cK` (`pc = 12`), `cubicStoreOut` (`4` steps).
                let P₀_acc := P₀_J ++ [StdInstr.sub cJ cOne cOne]
                let innerBodyStd := cubicInnerBody.map Instr.toStd
                let storeStd := cubicStoreOut.map Instr.toStd
                let P₂_J_tail := [StdInstr.add cJ cJ cOne, StdInstr.sub cCond cJ cN,
                  StdInstr.bltz cCond 11] ++ P₂_J
                let P_full_J := P₀_J ++ countedLoopStd cJ cOne cN cCond P₀_J.length midBodyStd ++ P₂_J
                -- Step 1 (`pc = 11`): `.sub cAcc cOne cOne` sets `cAcc := 0`.
                let m_acc0 : Int → BitVec W := fun x =>
                  if x = cAcc then BitVec.ofInt W 0 else m_j x
                have hstep_acc0 : ∀ t_rem : ℕ,
                    execStd P_full_J ((1 + (1 + n * 13) + 4) + t_rem) 11 m_j =
                      execStd P_full_J (((1 + n * 13) + (4 + t_rem))) 12 m_acc0 := by
                  intro t_rem
                  have hget11 : P_full_J.getD 11 .reject = .sub cAcc cOne cOne := rfl
                  have ht : (1 + (1 + n * 13) + 4) + t_rem =
                      ((1 + n * 13) + (4 + t_rem)) + 1 := by omega
                  rw [ht, execStd, hget11]
                  dsimp only
                  congr 1
                  funext x
                  by_cases hx : x = cAcc
                  · subst hx; dsimp [m_acc0]; rw [BitVec.sub_self]
                  · dsimp [m_acc0]; simp [hx]
                -- Step 2 (`pc = 12`): inner `cK` loop (`1 + n * 13` steps).
                let P₀_K := P₀_acc ++ [StdInstr.sub cAcc cOne cOne]
                let P₂_K := storeStd ++ P₂_J_tail
                have hP_K : P_full_J =
                    P₀_K ++ countedLoopStd cK cOne cN cCond P₀_K.length innerBodyStd ++ P₂_K := rfl
                let InvK (k : ℕ) (m : Int → BitVec W) : Prop :=
                  BaseRegs m ∧
                  m cI = BitVec.ofInt W (i : Int) ∧
                  m cJ = BitVec.ofInt W (j : Int) ∧
                  m cK = BitVec.ofInt W (k : Int) ∧
                  m cAcc = BitVec.ofInt W
                    (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 < k),
                      A ⟨i, hi_lt⟩ u * B u ⟨j, hj_lt⟩) ∧
                  (∀ (i' j' : Fin n), i'.1 < i →
                    m (((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int)) =
                      BitVec.ofInt W (∑ u : Fin n, A i' u * B u j')) ∧
                  (∀ (j' : Fin n), j'.1 < j →
                    m (((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int)) =
                      BitVec.ofInt W (∑ u : Fin n, A ⟨i, hi_lt⟩ u * B u j'))
                obtain ⟨m_k_end, hInv_k_end, hrun_inner⟩ :=
                  execStd_counted_loop P₀_K innerBodyStd P₂_K
                    cK cOne cN cCond
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (N := n) (t_body := 10) hn_pos hNW InvK
                    (fun k m _ hinv => ⟨hinv.2.2.2.1, hinv.1.2.1, hinv.1.2.2.1⟩)
                    (fun k m_k hk_lt hinv_k => by
                      -- `innerBodyStd` is 10 straight-line instructions!
                      rcases hinv_k with ⟨hbase, hmI, hmJ, hmK, hmAcc, hmOut1, hmOut2⟩
                      rcases hbase with ⟨hmZ, hm1, hmN, hmN2, hmBB, hmBO, hmIn⟩
                      have hik_le : 1 + (i * n + k) ≤ n * n := by
                        have hi1 : i + 1 ≤ n := hi_lt
                        have hk1 : k + 1 ≤ n := hk_lt
                        nlinarith
                      have hkj_le : 1 + n * n + (k * n + j) ≤ 2 * n * n := by
                        have hk1 : k + 1 ≤ n := hk_lt
                        have hj1 : j + 1 ≤ n := hj_lt
                        nlinarith
                      have haddrA_val :
                          (BitVec.ofInt W (1 + ((i : Int) * (n : Int) + (k : Int)))).toInt =
                            ((1 + (i * n + k) : ℕ) : Int) := by
                        have hcast : (1 + ((i : Int) * (n : Int) + (k : Int))) =
                            ((1 + (i * n + k) : ℕ) : Int) := by push_cast; ring
                        rw [hcast]
                        apply toInt_ofInt_of_two_mul_le
                        simp only [Int.natAbs_natCast, sq] at *
                        nlinarith
                      have haddrB_val :
                          (BitVec.ofInt W (((1 + n * n : ℕ) : Int) +
                              ((k : Int) * (n : Int) + (j : Int)))).toInt =
                            ((1 + n * n + (k * n + j) : ℕ) : Int) := by
                        have hcast : (((1 + n * n : ℕ) : Int) +
                            ((k : Int) * (n : Int) + (j : Int))) =
                            ((1 + n * n + (k * n + j) : ℕ) : Int) := by push_cast; ring
                        rw [hcast]
                        apply toInt_ofInt_of_two_mul_le
                        simp only [Int.natAbs_natCast, sq] at *
                        nlinarith
                      have hcellA_m :
                          m_k (((1 + (i * n + k) : ℕ) : Int)) =
                            BitVec.ofInt W (A ⟨i, hi_lt⟩ ⟨k, hk_lt⟩) := by
                        have hbound : ((1 + (i * n + k) : ℕ) : Int) ≤ ((2 * n * n : ℕ) : Int) := by
                          omega
                        rw [hmIn _ (by omega) hbound]
                        exact loadWords_input_A A B ⟨i, hi_lt⟩ ⟨k, hk_lt⟩
                      have hcellB_m :
                          m_k (((1 + n * n + (k * n + j) : ℕ) : Int)) =
                            BitVec.ofInt W (B ⟨k, hk_lt⟩ ⟨j, hj_lt⟩) := by
                        have hbound :
                            ((1 + n * n + (k * n + j) : ℕ) : Int) ≤ ((2 * n * n : ℕ) : Int) := by
                          omega
                        rw [hmIn _ (by omega) hbound]
                        exact loadWords_input_B A B ⟨k, hk_lt⟩ ⟨j, hj_lt⟩
                      obtain ⟨m_ib, hrun_ib⟩ :
                          ∃ m_ib, runStraightLine innerBodyStd m_k = some m_ib :=
                        ⟨_, rfl⟩
                      refine ⟨m_ib, fun t_rem => ?_, ?_, ?_, ?_, ?_⟩
                      · have hblk := execStd_straightLine_block
                          (P₀_K ++ [StdInstr.sub cK cOne cOne]) innerBodyStd
                          ([StdInstr.add cK cK cOne, StdInstr.sub cCond cK cN,
                            StdInstr.bltz cCond (P₀_K.length + 1)] ++ P₂_K)
                          t_rem m_k m_ib hrun_ib
                        have hlen_ib : innerBodyStd.length = 10 := rfl
                        have hpc_ib : (P₀_K ++ [StdInstr.sub cK cOne cOne]).length =
                            P₀_K.length + 1 := by simp
                        rw [hpc_ib, hlen_ib] at hblk
                        simpa [countedLoopStd, List.append_assoc, hlen_ib] using hblk
                      · dsimp [innerBodyStd, cubicInnerBody, Instr.toStd, runStraightLine,
                          stepStraightLine] at hrun_ib
                        injection hrun_ib with hm_ib; subst hm_ib
                        simp [hmK, show cK ≠ cAcc by decide, show cK ≠ cProd by decide,
                          show cK ≠ cValB by decide, show cK ≠ cAddr by decide,
                          show cK ≠ cValA by decide]
                      · dsimp [innerBodyStd, cubicInnerBody, Instr.toStd, runStraightLine,
                          stepStraightLine] at hrun_ib
                        injection hrun_ib with hm_ib; subst hm_ib
                        simp [hm1, show cOne ≠ cAcc by decide, show cOne ≠ cProd by decide,
                          show cOne ≠ cValB by decide, show cOne ≠ cAddr by decide,
                          show cOne ≠ cValA by decide]
                      · dsimp [innerBodyStd, cubicInnerBody, Instr.toStd, runStraightLine,
                          stepStraightLine] at hrun_ib
                        injection hrun_ib with hm_ib; subst hm_ib
                        simp [hmN, show cN ≠ cAcc by decide, show cN ≠ cProd by decide,
                          show cN ≠ cValB by decide, show cN ≠ cAddr by decide,
                          show cN ≠ cValA by decide]
                      · dsimp [innerBodyStd, cubicInnerBody, Instr.toStd, runStraightLine,
                          stepStraightLine] at hrun_ib
                        injection hrun_ib with hm_ib; subst hm_ib
                        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
                        · simp [hmZ, show cZero ≠ cCond by decide, show cZero ≠ cK by decide,
                            show cZero ≠ cAcc by decide, show cZero ≠ cProd by decide,
                            show cZero ≠ cValB by decide, show cZero ≠ cAddr by decide,
                            show cZero ≠ cValA by decide]
                        · simp [hm1, show cOne ≠ cCond by decide, show cOne ≠ cK by decide,
                            show cOne ≠ cAcc by decide, show cOne ≠ cProd by decide,
                            show cOne ≠ cValB by decide, show cOne ≠ cAddr by decide,
                            show cOne ≠ cValA by decide]
                        · simp [hmN, show cN ≠ cCond by decide, show cN ≠ cK by decide,
                            show cN ≠ cAcc by decide, show cN ≠ cProd by decide,
                            show cN ≠ cValB by decide, show cN ≠ cAddr by decide,
                            show cN ≠ cValA by decide]
                        · simp [hmN2, show cN2 ≠ cCond by decide, show cN2 ≠ cK by decide,
                            show cN2 ≠ cAcc by decide, show cN2 ≠ cProd by decide,
                            show cN2 ≠ cValB by decide, show cN2 ≠ cAddr by decide,
                            show cN2 ≠ cValA by decide]
                        · simp [hmBB, show cBaseB ≠ cCond by decide, show cBaseB ≠ cK by decide,
                            show cBaseB ≠ cAcc by decide, show cBaseB ≠ cProd by decide,
                            show cBaseB ≠ cValB by decide, show cBaseB ≠ cAddr by decide,
                            show cBaseB ≠ cValA by decide]
                        · simp [hmBO, show cBaseOut ≠ cCond by decide, show cBaseOut ≠ cK by decide,
                            show cBaseOut ≠ cAcc by decide, show cBaseOut ≠ cProd by decide,
                            show cBaseOut ≠ cValB by decide, show cBaseOut ≠ cAddr by decide,
                            show cBaseOut ≠ cValA by decide]
                        · intro a ha0 ha_le
                          have h1 : a ≠ cCond := by unfold cCond; omega
                          have h2 : a ≠ cK := by unfold cK; omega
                          have h3 : a ≠ cAcc := by unfold cAcc; omega
                          have h4 : a ≠ cProd := by unfold cProd; omega
                          have h5 : a ≠ cValB := by unfold cValB; omega
                          have h6 : a ≠ cAddr := by unfold cAddr; omega
                          have h7 : a ≠ cValA := by unfold cValA; omega
                          simp [h1, h2, h3, h4, h5, h6, h7, hmIn a ha0 ha_le]
                        · simp [hmI, show cI ≠ cCond by decide, show cI ≠ cK by decide,
                            show cI ≠ cAcc by decide, show cI ≠ cProd by decide,
                            show cI ≠ cValB by decide, show cI ≠ cAddr by decide,
                            show cI ≠ cValA by decide]
                        · simp [hmJ, show cJ ≠ cCond by decide, show cJ ≠ cK by decide,
                            show cJ ≠ cAcc by decide, show cJ ≠ cProd by decide,
                            show cJ ≠ cValB by decide, show cJ ≠ cAddr by decide,
                            show cJ ≠ cValA by decide]
                        · simp [show cK ≠ cCond by decide]
                        · -- `cAcc` update: adds `A i k * B k j`!
                          simp only [show cAcc ≠ cCond by decide, show cAcc ≠ cK by decide,
                            ↓reduceIte, show cAcc ≠ cProd by decide, show cAcc ≠ cValB by decide,
                            show cAcc ≠ cAddr by decide, show cAcc ≠ cValA by decide,
                            show cValA ≠ cValB by decide, show cValA ≠ cAddr by decide,
                            show cBaseB ≠ cValA by decide, show cBaseB ≠ cAddr by decide,
                            show cJ ≠ cValA by decide, show cJ ≠ cAddr by decide,
                            show cN ≠ cValA by decide, show cN ≠ cAddr by decide,
                            show cK ≠ cValA by decide, show cK ≠ cAddr by decide,
                            show cOne ≠ cAddr by decide, hmAcc, hmI, hmJ, hmK, hmN, hm1, hmBB]
                          rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← BitVec.ofInt_add,
                            haddrA_val,
                            ← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← BitVec.ofInt_add,
                            haddrB_val]
                          have ha_ne : (((1 + (i * n + k) : ℕ) : Int)) ≠ cAddr := by c_omega
                          have hb_ne1 : (((1 + n * n + (k * n + j) : ℕ) : Int)) ≠ cAddr := by c_omega
                          have hb_ne2 : (((1 + n * n + (k * n + j) : ℕ) : Int)) ≠ cValA := by c_omega
                          simp only [ha_ne, hb_ne1, hb_ne2, ↓reduceIte, hcellA_m, hcellB_m]
                          rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add]
                          congr 1
                          let kFin : Fin n := ⟨k, hk_lt⟩
                          have hfilt :
                              (Finset.univ.filter fun u : Fin n => u.1 < k + 1) =
                                insert kFin (Finset.univ.filter fun u : Fin n => u.1 < k) := by
                            ext u
                            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                              Finset.mem_insert, Fin.ext_iff, kFin]
                            omega
                          have hnotMem :
                              kFin ∉ (Finset.univ.filter fun u : Fin n => u.1 < k) := by
                            simp [kFin]
                          rw [hfilt, Finset.sum_insert hnotMem, add_comm]
                        · intro i' j' hi'
                          dsimp only
                          simp only [show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cCond by c_omega,
                            show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cK by c_omega,
                            show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cAcc by c_omega,
                            show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cProd by c_omega,
                            show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cValB by c_omega,
                            show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cAddr by c_omega,
                            show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cValA by c_omega,
                            ↓reduceIte, hmOut1 i' j' hi']
                        · intro j' hj'
                          dsimp only
                          simp only [show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cCond by c_omega,
                            show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cK by c_omega,
                            show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cAcc by c_omega,
                            show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cProd by c_omega,
                            show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cValB by c_omega,
                            show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cAddr by c_omega,
                            show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cValA by c_omega,
                            ↓reduceIte, hmOut2 j' hj'])
                    m_acc0
                    (by dsimp [m_acc0]; simp [show cOne ≠ cAcc by decide, hinv_j.1.2.1])
                    (by
                      rcases hinv_j with ⟨hbase, hmI, hmJ, hmOut1, hmOut2⟩
                      rcases hbase with ⟨hmZ, hm1, hmN, hmN2, hmBB, hmBO, hmIn⟩
                      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, by simp, ?_, ?_, ?_⟩
                      · simp [m_acc0, hmZ, show cZero ≠ cK by decide, show cZero ≠ cAcc by decide]
                      · simp [m_acc0, hm1, show cOne ≠ cK by decide, show cOne ≠ cAcc by decide]
                      · simp [m_acc0, hmN, show cN ≠ cK by decide, show cN ≠ cAcc by decide]
                      · simp [m_acc0, hmN2, show cN2 ≠ cK by decide, show cN2 ≠ cAcc by decide]
                      · simp [m_acc0, hmBB, show cBaseB ≠ cK by decide, show cBaseB ≠ cAcc by decide]
                      · simp [m_acc0, hmBO, show cBaseOut ≠ cK by decide,
                          show cBaseOut ≠ cAcc by decide]
                      · intro a ha0 ha_le
                        have h1 : a ≠ cK := by unfold cK; omega
                        have h2 : a ≠ cAcc := by unfold cAcc; omega
                        simp [m_acc0, h1, h2, hmIn a ha0 ha_le]
                      · simp [m_acc0, hmI, show cI ≠ cK by decide, show cI ≠ cAcc by decide]
                      · simp [m_acc0, hmJ, show cJ ≠ cK by decide, show cJ ≠ cAcc by decide]
                      · simp [m_acc0, show cAcc ≠ cK by decide]
                      · intro i' j' hi'
                        dsimp only [m_acc0]
                        simp only [show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cK by c_omega,
                          show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cAcc by c_omega,
                          ↓reduceIte, hmOut1 i' j' hi']
                      · intro j' hj'
                        dsimp only [m_acc0]
                        simp only [show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cK by c_omega,
                          show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cAcc by c_omega,
                          ↓reduceIte, hmOut2 j' hj'])
                -- Step 3 (`pc = 26`): `storeStd` (`4` straight-line instructions) stores `cAcc` into `1 + 2 n^2 + i * n + j`.
                rcases hInv_k_end with ⟨hbase_k, hmI_k, hmJ_k, _, hmAcc_k, hmOut1_k, hmOut2_k⟩
                rcases hbase_k with ⟨hmZ_k, hm1_k, hmN_k, hmN2_k, hmBB_k, hmBO_k, hmIn_k⟩
                have hfilt_all :
                    (Finset.univ.filter fun u : Fin n => u.1 < n) = Finset.univ := by
                  ext u; simp
                rw [hfilt_all] at hmAcc_k
                obtain ⟨m_st, hrun_st⟩ : ∃ m_st, runStraightLine storeStd m_k_end = some m_st :=
                  ⟨_, rfl⟩
                have haddrOut_val :
                    (BitVec.ofInt W (((1 + 2 * n * n : ℕ) : Int) +
                        ((i : Int) * (n : Int) + (j : Int)))).toInt =
                      ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) := by
                  have hcast : (((1 + 2 * n * n : ℕ) : Int) +
                      ((i : Int) * (n : Int) + (j : Int))) =
                      ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) := by push_cast; ring
                  rw [hcast]
                  apply toInt_ofInt_of_two_mul_le
                  have hi1 : i + 1 ≤ n := hi_lt
                  have hj1 : j + 1 ≤ n := hj_lt
                  have : 1 + 2 * n * n + (i * n + j) ≤ 3 * n * n := by nlinarith
                  simp only [Int.natAbs_natCast, sq] at *
                  nlinarith
                refine ⟨m_st, fun t_rem => ?_, ?_, ?_, ?_, ?_⟩
                · have ht_rw : (6 + 13 * n) + t_rem = (1 + (1 + n * 13) + 4) + t_rem := by ring
                  have hlen_mid : midBodyStd.length = 19 := rfl
                  change execStd P_full_J ((6 + 13 * n) + t_rem) 11 m_j =
                    execStd P_full_J t_rem (10 + 1 + midBodyStd.length) m_st
                  rw [hlen_mid, ht_rw, hstep_acc0 t_rem, hP_K]
                  have hlen_P0K : P₀_K.length = 12 := rfl
                  have hlen_ib : innerBodyStd.length = 10 := rfl
                  have hlen_st : storeStd.length = 4 := rfl
                  rw [← hlen_P0K, hrun_inner (4 + t_rem)]
                  have hblk := execStd_straightLine_block
                    (P₀_K ++ countedLoopStd cK cOne cN cCond P₀_K.length innerBodyStd)
                    storeStd P₂_J_tail t_rem m_k_end m_st hrun_st
                  have hpc1 :
                      (P₀_K ++ countedLoopStd cK cOne cN cCond P₀_K.length innerBodyStd).length =
                        P₀_K.length + (innerBodyStd.length + 4) := by simp
                  have hpc2 : P₀_K.length + (innerBodyStd.length + 4) + 4 = 10 + 1 + 19 := by
                    rw [hlen_P0K, hlen_ib]
                  rw [hpc1, hlen_st, hpc2] at hblk
                  simpa [P₂_K, List.append_assoc] using hblk
                · dsimp [storeStd, cubicStoreOut, Instr.toStd, runStraightLine,
                    stepStraightLine] at hrun_st
                  injection hrun_st with hm_st; subst hm_st
                  simp only [hmI_k, hmJ_k, hmN_k, hmBO_k,
                    show cJ ≠ cAddr by decide, show cBaseOut ≠ cAddr by decide, ↓reduceIte,
                    ← BitVec.ofInt_mul, ← BitVec.ofInt_add, haddrOut_val,
                    show cJ ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by c_omega]
                · dsimp [storeStd, cubicStoreOut, Instr.toStd, runStraightLine,
                    stepStraightLine] at hrun_st
                  injection hrun_st with hm_st; subst hm_st
                  simp only [hmI_k, hmJ_k, hmN_k, hmBO_k, hm1_k,
                    show cJ ≠ cAddr by decide, show cBaseOut ≠ cAddr by decide,
                    show cOne ≠ cAddr by decide, ↓reduceIte,
                    ← BitVec.ofInt_mul, ← BitVec.ofInt_add, haddrOut_val,
                    show cOne ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by c_omega]
                · dsimp [storeStd, cubicStoreOut, Instr.toStd, runStraightLine,
                    stepStraightLine] at hrun_st
                  injection hrun_st with hm_st; subst hm_st
                  simp only [hmI_k, hmJ_k, hmN_k, hmBO_k,
                    show cJ ≠ cAddr by decide, show cN ≠ cAddr by decide,
                    show cBaseOut ≠ cAddr by decide, ↓reduceIte,
                    ← BitVec.ofInt_mul, ← BitVec.ofInt_add, haddrOut_val,
                    show cN ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by c_omega]
                · dsimp [storeStd, cubicStoreOut, Instr.toStd, runStraightLine,
                    stepStraightLine] at hrun_st
                  injection hrun_st with hm_st; subst hm_st
                  simp only [hmI_k, hmJ_k, hmN_k, hmBO_k, hmAcc_k,
                    show cJ ≠ cAddr by decide, show cBaseOut ≠ cAddr by decide,
                    show cAcc ≠ cAddr by decide, ↓reduceIte,
                    ← BitVec.ofInt_mul, ← BitVec.ofInt_add, haddrOut_val]
                  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by simp [show cJ ≠ cCond by decide],
                    ?_, ?_⟩
                  · dsimp only
                    simp only [hmZ_k, show cZero ≠ cCond by decide, show cZero ≠ cJ by decide,
                      show cZero ≠ cAddr by decide,
                      show cZero ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by c_omega,
                      ↓reduceIte]
                  · dsimp only
                    simp only [hm1_k, show cOne ≠ cCond by decide, show cOne ≠ cJ by decide,
                      show cOne ≠ cAddr by decide,
                      show cOne ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by c_omega,
                      ↓reduceIte]
                  · dsimp only
                    simp only [hmN_k, show cN ≠ cCond by decide, show cN ≠ cJ by decide,
                      show cN ≠ cAddr by decide,
                      show cN ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by c_omega,
                      ↓reduceIte]
                  · dsimp only
                    simp only [hmN2_k, show cN2 ≠ cCond by decide, show cN2 ≠ cJ by decide,
                      show cN2 ≠ cAddr by decide,
                      show cN2 ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by c_omega,
                      ↓reduceIte]
                  · dsimp only
                    simp only [hmBB_k, show cBaseB ≠ cCond by decide, show cBaseB ≠ cJ by decide,
                      show cBaseB ≠ cAddr by decide,
                      show cBaseB ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by c_omega,
                      ↓reduceIte]
                  · dsimp only
                    simp only [hmBO_k, show cBaseOut ≠ cCond by decide, show cBaseOut ≠ cJ by decide,
                      show cBaseOut ≠ cAddr by decide,
                      show cBaseOut ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by c_omega,
                      ↓reduceIte]
                  · intro a ha0 ha_le
                    dsimp only
                    simp only [show a ≠ cCond by c_omega, show a ≠ cJ by c_omega,
                      show a ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by omega,
                      show a ≠ cAddr by c_omega, ↓reduceIte, hmIn_k a ha0 ha_le]
                  · dsimp only
                    simp only [hmI_k, show cI ≠ cCond by decide, show cI ≠ cJ by decide,
                      show cI ≠ cAddr by decide,
                      show cI ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by c_omega,
                      ↓reduceIte]
                  · intro i' j' hi'
                    have hj' : j'.1 < n := j'.2
                    have hlt_cell : i'.1 * n + j'.1 < i * n := by
                      have : i'.1 + 1 ≤ i := hi'
                      nlinarith
                    dsimp only
                    simp only [show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cCond by c_omega,
                      show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cJ by c_omega,
                      show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠
                        ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by omega,
                      show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cAddr by c_omega,
                      ↓reduceIte, hmOut1_k i' j' hi']
                  · intro j' hj'
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt_j | heq_j
                    · dsimp only
                      simp only [show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cCond by c_omega,
                        show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cJ by c_omega,
                        show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠
                          ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) by omega,
                        show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cAddr by c_omega,
                        ↓reduceIte, hmOut2_k j' hlt_j]
                    · have hj_eq : j' = ⟨j, hj_lt⟩ := Fin.ext heq_j
                      subst hj_eq
                      dsimp only
                      simp only [show ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) ≠ cCond by c_omega,
                        show ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) ≠ cJ by c_omega,
                        ↓reduceIte])
              m_i
              hinv_i.1.2.1
              (by
                rcases hinv_i with ⟨hbase, hmI, hmOut1⟩
                rcases hbase with ⟨hmZ, hm1, hmN, hmN2, hmBB, hmBO, hmIn⟩
                refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by simp, ?_, fun _ h => (Nat.not_lt_zero _ h).elim⟩
                · simp [hmZ, show cZero ≠ cJ by decide]
                · simp [hm1, show cOne ≠ cJ by decide]
                · simp [hmN, show cN ≠ cJ by decide]
                · simp [hmN2, show cN2 ≠ cJ by decide]
                · simp [hmBB, show cBaseB ≠ cJ by decide]
                · simp [hmBO, show cBaseOut ≠ cJ by decide]
                · intro a ha0 ha_le
                  simp [show a ≠ cJ by c_omega, hmIn a ha0 ha_le]
                · simp [hmI, show cI ≠ cJ by decide]
                · intro i' j' hi'
                  dsimp only
                  simp only [show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cJ by c_omega,
                    ↓reduceIte, hmOut1 i' j' hi'])
          rcases hInv_j_end with ⟨hbase_j, hmI_j, _, hmOut1_j, hmOut2_j⟩
          refine ⟨m_j_end, fun t_rem => ?_, hmI_j, hbase_j.2.1, hbase_j.2.2.1, ?_⟩
          · rw [hlen_init, hP_J]
            have hlen_P0J : P₀_J.length = 10 := rfl
            have hlen_mid : midBodyStd.length = 19 := rfl
            have hlen_ob : outerBodyStd.length = 23 := rfl
            have ht_mid : 1 + n * (9 + 13 * n) + t_rem = 1 + n * (6 + 13 * n + 3) + t_rem := by
              ring
            rw [ht_mid, hlen_ob]
            simpa [hlen_P0J, hlen_mid] using hrun_mid t_rem
          · rcases hbase_j with ⟨hmZ_j, hm1_j, hmN_j, hmN2_j, hmBB_j, hmBO_j, hmIn_j⟩
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [show cI ≠ cCond by decide], ?_⟩
            · simp [hmZ_j, show cZero ≠ cCond by decide, show cZero ≠ cI by decide]
            · simp [hm1_j, show cOne ≠ cCond by decide, show cOne ≠ cI by decide]
            · simp [hmN_j, show cN ≠ cCond by decide, show cN ≠ cI by decide]
            · simp [hmN2_j, show cN2 ≠ cCond by decide, show cN2 ≠ cI by decide]
            · simp [hmBB_j, show cBaseB ≠ cCond by decide, show cBaseB ≠ cI by decide]
            · simp [hmBO_j, show cBaseOut ≠ cCond by decide, show cBaseOut ≠ cI by decide]
            · intro a ha0 ha_le
              simp [show a ≠ cCond by c_omega, show a ≠ cI by c_omega, hmIn_j a ha0 ha_le]
            · intro i' j' hi'
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt_i | heq_i
              · dsimp only
                simp only [show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cCond by c_omega,
                  show ((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int) ≠ cI by c_omega,
                  ↓reduceIte, hmOut1_j i' j' hlt_i]
              · have hi_eq : i' = ⟨i, hi_lt⟩ := Fin.ext heq_i
                subst hi_eq
                dsimp only
                simp only [show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cCond by c_omega,
                  show ((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int) ≠ cI by c_omega,
                  ↓reduceIte, hmOut2_j j' j'.2])
        m_init9
        hm9_regs.2.1
        (by
          rcases hm9_regs with ⟨hmZ, hm1, hmN, hmN2, hmBB, hmBO⟩
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
          · simp [hmZ, show cZero ≠ cI by decide]
          · simp [hm1, show cOne ≠ cI by decide]
          · simp [hmN, show cN ≠ cI by decide]
          · simp [hmN2, show cN2 ≠ cI by decide]
          · simp [hmBB, show cBaseB ≠ cI by decide]
          · simp [hmBO, show cBaseOut ≠ cI by decide]
          · intro a ha0 _
            have h1 : a ≠ cI := by unfold cI; omega
            simp [h1, hm9_mem a ha0])
    -- Final `.accept` at `pc = 9 + (outerBodyStd.length + 4)`.
    have htime_eq : uniformCubicTime n =
        8 + ((1 + n * ((1 + n * (9 + 13 * n)) + 3)) + 1) := by
      unfold uniformCubicTime; ring
    have hex_final : exec uniformCubicMatMulProg (uniformCubicTime n) 0 m₀ =
        some (true, m_done) := by
      rw [← execStd_map_toStd]
      change execStd P_std (uniformCubicTime n) 0 m₀ = some (true, m_done)
      rw [htime_eq, hinit8, hP_decomp]
      change execStd
          (cubicInit.map Instr.toStd ++
            countedLoopStd cI cOne cN cCond (cubicInit.map Instr.toStd).length outerBodyStd ++
            [StdInstr.accept])
          ((1 + n * ((1 + n * (9 + 13 * n)) + 3)) + 1)
          (cubicInit.map Instr.toStd).length m_init9 = some (true, m_done)
      rw [hrun_outer 1]
      have hget_acc :
          (cubicInit.map Instr.toStd ++
            countedLoopStd cI cOne cN cCond (cubicInit.map Instr.toStd).length outerBodyStd ++
            [StdInstr.accept]).getD
            ((cubicInit.map Instr.toStd).length + (outerBodyStd.length + 4)) .reject =
          .accept := rfl
      rw [execStd, hget_acc]
    refine ⟨true, m_done, hex_final, ⟨fun _ => trivial, fun _ => rfl⟩, ?_⟩
    intro i j
    have hlen_in : (IntMatMulProblem.input (A, B)).length = 2 * n * n := by
      dsimp [IntMatMulProblem]
      have hlen_r : ∀ M_mat : Fin n → Fin n → Int, (rowByRow M_mat).length = n * n := fun M_mat => by
        unfold rowByRow rowByRowRect
        have hg : ∀ (m : ℕ) (F : Fin m → Fin n → Int),
            ((List.ofFn fun u : Fin m => List.ofFn fun v : Fin n => F u v).flatten).length = m * n := by
          intro m; induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro F; rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
              ih (fun a b => F a.succ b), Nat.succ_mul, add_comm]
        exact hg n M_mat
      rw [List.length_append, hlen_r, hlen_r]; ring
    rw [hlen_in]
    dsimp only
    rw [hInv_done.2.2 i j i.2]
    apply toInt_ofInt_of_two_mul_le
    have hsum_abs : (∑ k : Fin n, A i k * B k j).natAbs ≤ n * M ^ 2 := by
      have hterm : ∀ k : Fin n, (A i k * B k j).natAbs ≤ M ^ 2 := fun k => by
        rw [Int.natAbs_mul, sq]
        exact Nat.mul_le_mul (hA i k) (hB k j)
      have htri : ∀ (s : Finset (Fin n)),
          (∑ k ∈ s, A i k * B k j).natAbs ≤ ∑ k ∈ s, (A i k * B k j).natAbs := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      calc
        (∑ k : Fin n, A i k * B k j).natAbs
          ≤ ∑ k : Fin n, (A i k * B k j).natAbs := htri Finset.univ
        _ ≤ ∑ _k : Fin n, M ^ 2 := Finset.sum_le_sum fun k _ => hterm k
        _ = n * M ^ 2 := by simp
    omega

/-- **Non-Vacuity Witness at `W ≥ 6 * (Nat.log2 n + 1)` (`γ = 0`)**:
For all `n : ℕ`, all signed `[ -n, n ]`-bounded `n × n` integer matrices `A, B`, and every word
length `W ≥ 6 * (Nat.log2 n + 1)`, `uniformCubicMatMulProg` solves `IntMatMulProblem` in
`uniformCubicTime n` steps (confirming that `W ≥ max (6 * (Nat.log2 n + 1)) ⌈n^γ (log₂ n + 1)⌉`
never overflows addresses or signed `n³` inner products at `γ = 0`). -/
theorem uniformCubicMatMulProg_solves_at_six_log {n W : ℕ}
    (hW : 6 * (Nat.log2 n + 1) ≤ W)
    (A B : Fin n → Fin n → Int)
    (hA : ∀ i k, (A i k).natAbs ≤ n)
    (hB : ∀ k j, (B k j).natAbs ≤ n) :
    IntMatMulProblem.SolvedBy (n := n) (A, B) uniformCubicMatMulProg W (uniformCubicTime n) := by
  let L := Nat.log2 n + 1
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hn_lt : n < 2 ^ L := Nat.lt_log2_self
  have hpow6 : (2 ^ L) ^ 6 ≤ 2 ^ W := by
    rw [← pow_mul, mul_comm L 6]
    exact Nat.pow_le_pow_right (by omega) hW
  have h2L : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL_pos
  have hAddr : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W := by
    refine le_trans ?_ hpow6
    have hn1 : n + 1 ≤ 2 ^ L := hn_lt
    have h6_exp : (2 ^ L) ^ 6 = (2 ^ L) ^ 3 * (2 ^ L) ^ 2 * 2 ^ L := by ring
    have hc1 : 8 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left h2L 3
    have hc2 : n ^ 2 + 1 ≤ (2 ^ L) ^ 2 := by nlinarith
    nlinarith
  have hVal : 2 * (n * n ^ 2 + 1) ≤ 2 ^ W := by
    refine le_trans ?_ hpow6
    have hn1 : n + 1 ≤ 2 ^ L := hn_lt
    have hc1 : n * n ^ 2 + 1 ≤ (2 ^ L) ^ 3 := by
      have hpow3 : n ^ 3 < (2 ^ L) ^ 3 := Nat.pow_lt_pow_left hn_lt (by decide)
      have heq3 : n * n ^ 2 = n ^ 3 := by ring
      omega
    have hc2 : 8 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left h2L 3
    have h6_exp : (2 ^ L) ^ 6 = (2 ^ L) ^ 3 * (2 ^ L) ^ 3 := by ring
    nlinarith
  exact uniformCubicMatMulProg_solves_signed hAddr hVal A B hA hB

/-- **Uniform `O(log n)`-Word Minimal Arithmetic Word-RAM Solvability in Cubic Time `O(n³)`**:
`IntMatMulProblem.SolvedInTime 3` holds unconditionally via the single fixed program
`uniformCubicMatMulProg`. -/
theorem intMatMulProblem_solvedInTime_three : IntMatMulProblem.SolvedInTime 3 := by
  intro κ
  refine ⟨uniformCubicMatMulProg, 2 * κ + 6, uniformCubicTime, bigO_uniformCubicTime, ?_⟩
  intro n ⟨A, B⟩ hin W hW
  have hA : ∀ i k, (A i k).natAbs ≤ n ^ κ := fun i k => by
    apply hin (A i k)
    dsimp [IntMatMulProblem]
    apply List.mem_append_left
    have hget := loadWords_input_A (W := 1) A B i k
    unfold rowByRow rowByRowRect
    rw [List.mem_flatten]
    exact ⟨List.ofFn fun v => A i v, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨k, rfl⟩⟩
  have hB : ∀ k j, (B k j).natAbs ≤ n ^ κ := fun k j => by
    apply hin (B k j)
    dsimp [IntMatMulProblem]
    apply List.mem_append_right
    unfold rowByRow rowByRowRect
    rw [List.mem_flatten]
    exact ⟨List.ofFn fun v => B k v, List.mem_ofFn.mpr ⟨k, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩
  let L := Nat.log2 n + 1
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hn_lt : n < 2 ^ L := Nat.lt_log2_self
  have h2L : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL_pos
  have hpow6 : (2 ^ L) ^ 6 ≤ 2 ^ W := by
    rw [← pow_mul, mul_comm L 6]
    exact Nat.pow_le_pow_right (by omega) (le_trans (by dsimp [L]; nlinarith) hW)
  have hAddr : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W := by
    refine le_trans ?_ hpow6
    have hn1 : n + 1 ≤ 2 ^ L := hn_lt
    have hc1 : 8 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left h2L 3
    have hc2 : n ^ 2 + 1 ≤ (2 ^ L) ^ 2 := by nlinarith
    have h6_exp : (2 ^ L) ^ 6 = (2 ^ L) ^ 3 * (2 ^ L) ^ 2 * 2 ^ L := by ring
    nlinarith
  have hVal : 2 * (n * (n ^ κ) ^ 2 + 1) ≤ 2 ^ W := by
    have hpow_full : 2 ^ ((2 * κ + 6) * L) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by omega) hW
    refine le_trans ?_ hpow_full
    have hn_le : n ≤ 2 ^ L - 1 := Nat.le_sub_one_of_lt hn_lt
    have hnk : (n ^ κ) ^ 2 ≤ 2 ^ (2 * κ * L) := by
      calc
        (n ^ κ) ^ 2 = n ^ (2 * κ) := by rw [← pow_mul, mul_comm]
        _ ≤ (2 ^ L) ^ (2 * κ) := Nat.pow_le_pow_left hn_lt.le _
        _ = 2 ^ (2 * κ * L) := by rw [← pow_mul, mul_comm]
    have hprod_lt : n * (n ^ κ) ^ 2 + 1 ≤ 2 ^ L * 2 ^ (2 * κ * L) := by
      have hpos_k : 1 ≤ 2 ^ (2 * κ * L) := Nat.one_le_two_pow
      calc
        n * (n ^ κ) ^ 2 + 1 ≤ (2 ^ L - 1) * 2 ^ (2 * κ * L) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul hn_le hnk) 1
        _ ≤ (2 ^ L - 1) * 2 ^ (2 * κ * L) + 2 ^ (2 * κ * L) :=
          Nat.add_le_add_left hpos_k _
        _ = 2 ^ L * 2 ^ (2 * κ * L) := by
          have hle_mul : 2 ^ (2 * κ * L) ≤ 2 ^ L * 2 ^ (2 * κ * L) :=
            Nat.le_mul_of_pos_left _ (Nat.two_pow_pos L)
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hle_mul]
    calc
      2 * (n * (n ^ κ) ^ 2 + 1)
        ≤ 2 ^ L * (2 ^ L * 2 ^ (2 * κ * L)) := Nat.mul_le_mul h2L hprod_lt
      _ = 2 ^ ((2 + 2 * κ) * L) := by
        rw [← mul_assoc, ← pow_add, ← pow_add]
        congr 1; ring
      _ ≤ 2 ^ ((2 * κ + 6) * L) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  exact uniformCubicMatMulProg_solves_signed hAddr hVal A B hA hB

/-! ## Section 2: Fixed Uniform `O(n²)` Linear-Word `StdInstr` Solver (`uniformQuadraticMatMulProg`) -/

private def qZero : Int := -1
private def qOne : Int := -2
private def qN : Int := -3
private def qN2 : Int := -4
private def qBaseB : Int := -5
private def qBaseOut : Int := -6
private def qCond : Int := -7
private def qL : Int := -8
private def qP : Int := -9
private def qN1 : Int := -10
private def qM : Int := -11
private def qS : Int := -12
private def qRadix : Int := -13
private def qMask : Int := -14
private def qShift : Int := -15
private def qNM2 : Int := -16
private def qI : Int := -17
private def qJ : Int := -18
private def qK : Int := -19
private def qPack : Int := -20
private def qSum : Int := -21
private def qPow : Int := -22
private def qAddr : Int := -23
private def qVal : Int := -24
private def qTmp : Int := -25

private def addrRowPack (i : ℕ) : Int := - (100 + (i : Int))
private def addrRowSum (n i : ℕ) : Int := - (100 + (n : Int) + (i : Int))
private def addrColPack (n j : ℕ) : Int := - (100 + 2 * (n : Int) + (j : Int))
private def addrColSum (n j : ℕ) : Int := - (100 + 3 * (n : Int) + (j : Int))

local macro "q_omega" : tactic =>
  `(tactic| ((try dsimp only [qZero, qOne, qN, qN2, qBaseB, qBaseOut, qCond, qL, qP, qN1, qM, qS, qRadix, qMask, qShift, qNM2, qI, qJ, qK, qPack, qSum, qPow, qAddr, qVal, qTmp, addrRowPack, addrRowSum, addrColPack, addrColSum] at *); omega))

/-- Prefix `0 .. 18` (`length = 19`): handles `n = 0` fast accept and computes `qL = Nat.log2 n + 1`
for all `n ≥ 1`, landing at `pc = 19`. -/
private def quadLogPrefix : List StdInstr :=
  [.const qZero 0,          -- 0
   .const qOne 1,           -- 1
   .load qN qZero,          -- 2: qN := n
   .sub qCond qZero qN,     -- 3: qCond := -n
   .bltz qCond 6,           -- 4: if n > 0 jump to 6
   .accept,                 -- 5: n = 0 accept
   .mul qN2 qN qN,          -- 6: qN2 := n^2
   .add qBaseB qOne qN2,    -- 7: qBaseB := 1 + n^2
   .add qBaseOut qBaseB qN2,-- 8: qBaseOut := 1 + 2*n^2
   .add qN1 qN qOne,        -- 9: qN1 := n + 1
   .const qL 1,             -- 10: qL := 1
   .const qP 2,             -- 11: qP := 2
   .sub qCond qP qN1,       -- 12: qCond := qP - (n + 1)
   .bltz qCond 16,          -- 13: if qP < n + 1 jump to 16
   .sub qCond qZero qOne,   -- 14: qCond := -1
   .bltz qCond 19,          -- 15: jump to 19
   .add qL qL qOne,         -- 16: qL := qL + 1
   .add qP qP qP,           -- 17: qP := 2 * qP
   .bltz qCond 12]          -- 18: qCond < 0 still holds, jump to 12

/-- Straight-line setup (`13` instructions) computing `M = 2^(κ * L)`, `S = (2 * κ + 1) * L + 3`,
`Radix = 2^S`, `Mask = 2^S - 1`, `Shift = (n - 1) * S`, and `NM2 = n * M^2`. -/
private def quadParamSetup (κ : ℕ) : List StdInstr :=
  [.const qTmp κ,
   .mul qTmp qTmp qL,
   .shl qM qOne qTmp,
   .const qTmp (2 * κ + 1),
   .mul qS qTmp qL,
   .const qTmp 3,
   .add qS qS qTmp,
   .shl qRadix qOne qS,
   .sub qMask qRadix qOne,
   .sub qTmp qN qOne,
   .mul qShift qTmp qS,
   .mul qTmp qM qM,
   .mul qNM2 qN qTmp]

private def quadRowInnerBody : List StdInstr :=
  [.mul qAddr qI qN,
   .add qAddr qAddr qK,
   .add qAddr qOne qAddr,
   .load qVal qAddr,
   .add qVal qVal qM,
   .add qSum qSum qVal,
   .mul qTmp qVal qPow,
   .add qPack qPack qTmp,
   .mul qPow qPow qRadix]

private def quadRowStoreTail : List StdInstr :=
  [.const qTmp 100,
   .add qTmp qTmp qI,
   .sub qAddr qZero qTmp,
   .store qAddr qPack,
   .add qTmp qTmp qN,
   .sub qAddr qZero qTmp,
   .store qAddr qSum]

private def quadColInnerBody : List StdInstr :=
  [.sub qTmp qN qOne,
   .sub qTmp qTmp qK,
   .mul qAddr qTmp qN,
   .add qAddr qAddr qJ,
   .add qAddr qBaseB qAddr,
   .load qVal qAddr,
   .add qVal qVal qM,
   .add qSum qSum qVal,
   .mul qTmp qVal qPow,
   .add qPack qPack qTmp,
   .mul qPow qPow qRadix]

private def quadColStoreTail : List StdInstr :=
  [.const qTmp 100,
   .add qTmp qTmp qN,
   .add qTmp qTmp qN,
   .add qTmp qTmp qJ,
   .sub qAddr qZero qTmp,
   .store qAddr qPack,
   .add qTmp qTmp qN,
   .sub qAddr qZero qTmp,
   .store qAddr qSum]

private def quadExtractBody : List StdInstr :=
  [.const qTmp 100,
   .add qTmp qTmp qI,
   .sub qAddr qZero qTmp,
   .load qPack qAddr,
   .add qTmp qTmp qN,
   .sub qAddr qZero qTmp,
   .load qSum qAddr,
   .const qTmp 100,
   .add qTmp qTmp qN,
   .add qTmp qTmp qN,
   .add qTmp qTmp qJ,
   .sub qAddr qZero qTmp,
   .load qPow qAddr,
   .mul qVal qPack qPow,
   .shr qVal qVal qShift,
   .bitAnd qVal qVal qMask,
   .mul qTmp qM qSum,
   .sub qVal qVal qTmp,
   .const qTmp 100,
   .add qTmp qTmp qN,
   .add qTmp qTmp qN,
   .add qTmp qTmp qN,
   .add qTmp qTmp qJ,
   .sub qAddr qZero qTmp,
   .load qSum qAddr,
   .mul qTmp qM qSum,
   .sub qVal qVal qTmp,
   .add qVal qVal qNM2,
   .mul qAddr qI qN,
   .add qAddr qAddr qJ,
   .add qAddr qBaseOut qAddr,
   .store qAddr qVal]

private def quadPre1 (κ : ℕ) : List StdInstr :=
  quadLogPrefix ++ quadParamSetup κ

private def quadLoop1 (κ : ℕ) : List StdInstr :=
  let pc1 := (quadPre1 κ).length
  countedLoopStd qI qOne qN qCond pc1
    ([.const qPack 0, .const qSum 0, .const qPow 1] ++
      countedLoopStd qK qOne qN qCond (pc1 + 4) quadRowInnerBody ++
      quadRowStoreTail)

private def quadPre2 (κ : ℕ) : List StdInstr :=
  quadPre1 κ ++ quadLoop1 κ

private def quadLoop2 (κ : ℕ) : List StdInstr :=
  let pc2 := (quadPre2 κ).length
  countedLoopStd qJ qOne qN qCond pc2
    ([.const qPack 0, .const qSum 0, .const qPow 1] ++
      countedLoopStd qK qOne qN qCond (pc2 + 4) quadColInnerBody ++
      quadColStoreTail)

private def quadPre3 (κ : ℕ) : List StdInstr :=
  quadPre2 κ ++ quadLoop2 κ

private def quadLoop3 (κ : ℕ) : List StdInstr :=
  let pc3 := (quadPre3 κ).length
  countedLoopStd qI qOne qN qCond pc3
    (countedLoopStd qJ qOne qN qCond (pc3 + 1) quadExtractBody)

/-- **Single Fixed Uniform Quadratic-Time Linear-Word `StdInstr` Solver (`uniformQuadraticMatMulProg κ`)**:
Independent of `n` and `W`; reads `n = mem[0]`, computes runtime packing parameters for `[-n^κ, n^κ]`
signed matrices, packs shifted rows and columns in `O(n²)` steps, extracts all `n²` entries via
`BitVec W` Kronecker products, and unshifts exact signed outputs. -/
def uniformQuadraticMatMulProg (κ : ℕ) : List StdInstr :=
  quadPre3 κ ++ quadLoop3 κ ++ [.accept]

/-- Quadratic step bound `T_quad(n) = 100 * n ^ 2 + 100` for `uniformQuadraticMatMulProg κ`. -/
def uniformQuadraticTime (n : ℕ) : ℕ :=
  100 * n ^ 2 + 100

theorem bigO_uniformQuadraticTime : BigO uniformQuadraticTime 2 := by
  refine ⟨125, fun n hn => ?_⟩
  change (uniformQuadraticTime n) ^ (1 : ℕ) ≤ 125 * n ^ 2
  rw [pow_one]
  unfold uniformQuadraticTime
  nlinarith

private lemma shl_one_eq_ofNat {W s : ℕ} (hs : s < W) :
    (BitVec.ofInt W 1) <<< (BitVec.ofInt W (s : Int)).toNat = BitVec.ofNat W (2 ^ s) := by
  have hs_2W : s < 2 ^ W := lt_trans hs Nat.lt_two_pow_self
  have htoNat : (BitVec.ofInt W (s : Int)).toNat = s := by
    change (BitVec.ofNat W s).toNat = s
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_2W]
  rw [htoNat]
  apply BitVec.eq_of_toNat_eq
  have h1_lt : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  change (((BitVec.ofNat W 1) <<< s).toNat) = (BitVec.ofNat W (2 ^ s)).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1_lt, Nat.shiftLeft_eq, one_mul]

private lemma execStd_quadLogPrefix {W n : ℕ} (P_rest : List StdInstr)
    (hn_pos : 0 < n) (h4n_W : 2 * (4 * (2 ^ (Nat.log2 n + 1)) + 2) ≤ 2 ^ W)
    (m₀ : Int → BitVec W) (hm₀_0 : m₀ 0 = BitVec.ofInt W (n : Int)) :
    ∃ m₁₉ : Int → BitVec W,
      (∀ t_rem : ℕ,
        execStd (quadLogPrefix ++ P_rest) ((15 + 5 * Nat.log2 n) + t_rem) 0 m₀ =
          execStd (quadLogPrefix ++ P_rest) t_rem 19 m₁₉) ∧
      m₁₉ qZero = BitVec.ofInt W 0 ∧
      m₁₉ qOne = BitVec.ofInt W 1 ∧
      m₁₉ qN = BitVec.ofInt W (n : Int) ∧
      m₁₉ qN2 = BitVec.ofInt W ((n * n : ℕ) : Int) ∧
      m₁₉ qBaseB = BitVec.ofInt W ((1 + n * n : ℕ) : Int) ∧
      m₁₉ qBaseOut = BitVec.ofInt W ((1 + 2 * n * n : ℕ) : Int) ∧
      m₁₉ qL = BitVec.ofInt W ((Nat.log2 n + 1 : ℕ) : Int) ∧
      (∀ a : Int, 0 ≤ a → m₁₉ a = m₀ a) := by
  let P := quadLogPrefix ++ P_rest
  let L := Nat.log2 n + 1
  have hn_lt_2L : n < 2 ^ L := Nat.lt_log2_self
  have h2L_raw : 2 ^ L = 2 ^ (Nat.log2 n + 1) := rfl
  have hn_lt_raw : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2_log_le : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hget : ∀ k : ℕ, k < 19 → P.getD k .reject = quadLogPrefix.getD k .reject := by
    intro k hk
    dsimp [P]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by change k < 19; exact hk)]
  have hz_toInt : (BitVec.ofInt W 0).toInt = 0 :=
    toInt_ofInt_of_two_mul_le (by simp; omega)
  have hneg1_toInt : (BitVec.ofInt W (-1)).toInt = -1 :=
    toInt_ofInt_of_two_mul_le (by simp; omega)
  have hneg_n_toInt : (BitVec.ofInt W (-(n : Int))).toInt = -(n : Int) := by
    apply toInt_ofInt_of_two_mul_le
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    omega
  -- First `11` steps (`pc = 0 .. 11`, skipping `pc = 5`) reach `pc = 12` with `qL = 1, qP = 2`.
  obtain ⟨m₁₂, hstep11, hm12_regs, hm12_LP, hm12_mem⟩ :
      ∃ m₁₂ : Int → BitVec W,
        (∀ t_rem : ℕ, execStd P (11 + t_rem) 0 m₀ = execStd P t_rem 12 m₁₂) ∧
        (m₁₂ qZero = BitVec.ofInt W 0 ∧
         m₁₂ qOne = BitVec.ofInt W 1 ∧
         m₁₂ qN = BitVec.ofInt W (n : Int) ∧
         m₁₂ qN2 = BitVec.ofInt W ((n * n : ℕ) : Int) ∧
         m₁₂ qBaseB = BitVec.ofInt W ((1 + n * n : ℕ) : Int) ∧
         m₁₂ qBaseOut = BitVec.ofInt W ((1 + 2 * n * n : ℕ) : Int) ∧
         m₁₂ qN1 = BitVec.ofInt W ((n + 1 : ℕ) : Int)) ∧
        (m₁₂ qL = BitVec.ofInt W 1 ∧ m₁₂ qP = BitVec.ofInt W 2) ∧
        (∀ a : Int, 0 ≤ a → m₁₂ a = m₀ a) := by
    let s1 : Int → BitVec W := fun x => if x = qZero then BitVec.ofNat W 0 else m₀ x
    let s2 : Int → BitVec W := fun x => if x = qOne then BitVec.ofNat W 1 else s1 x
    let s3 : Int → BitVec W := fun x => if x = qN then s2 (s2 qZero).toInt else s2 x
    let s4 : Int → BitVec W := fun x => if x = qCond then s3 qZero - s3 qN else s3 x
    let s7 : Int → BitVec W := fun x => if x = qN2 then s4 qN * s4 qN else s4 x
    let s8 : Int → BitVec W := fun x => if x = qBaseB then s7 qOne + s7 qN2 else s7 x
    let s9 : Int → BitVec W := fun x => if x = qBaseOut then s8 qBaseB + s8 qN2 else s8 x
    let s10 : Int → BitVec W := fun x => if x = qN1 then s9 qN + s9 qOne else s9 x
    let s11 : Int → BitVec W := fun x => if x = qL then BitVec.ofNat W 1 else s10 x
    let s12 : Int → BitVec W := fun x => if x = qP then BitVec.ofNat W 2 else s11 x
    have hs2_z : s2 qZero = BitVec.ofInt W 0 := by
      dsimp [s2, s1]; simp only [show qZero ≠ qOne by decide, ↓reduceIte]
    have hs3_N : s3 qN = BitVec.ofInt W (n : Int) := by
      dsimp [s3]; rw [hs2_z, hz_toInt]
      dsimp [s2, s1]
      simp [show (0 : Int) ≠ qOne by decide, show (0 : Int) ≠ qZero by decide, hm₀_0]
    have hs4_cond : (s4 qCond).toInt = -(n : Int) := by
      dsimp [s4]
      have h3z : s3 qZero = BitVec.ofInt W 0 := by
        dsimp [s3]; simp [show qZero ≠ qN by decide, hs2_z]
      rw [h3z, hs3_N, ← bitvec_ofInt_sub, zero_sub, hneg_n_toInt]
    refine ⟨s12, fun t_rem => ?_, ?_, ?_, ?_⟩
    · have ht : 11 + t_rem = t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
      rw [ht]
      rw [execStd, hget 0 (by omega), show quadLogPrefix.getD 0 .reject = .const qZero 0 from rfl]
      change execStd P (t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 1 s1 = _
      rw [execStd, hget 1 (by omega), show quadLogPrefix.getD 1 .reject = .const qOne 1 from rfl]
      change execStd P (t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 2 s2 = _
      rw [execStd, hget 2 (by omega), show quadLogPrefix.getD 2 .reject = .load qN qZero from rfl]
      change execStd P (t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) 3 s3 = _
      rw [execStd, hget 3 (by omega), show quadLogPrefix.getD 3 .reject = .sub qCond qZero qN from rfl]
      change execStd P (t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1) 4 s4 = _
      rw [execStd, hget 4 (by omega), show quadLogPrefix.getD 4 .reject = .bltz qCond 6 from rfl]
      dsimp only
      rw [hs4_cond]
      simp only [eq_true (by omega : -(n : Int) < 0), ↓reduceIte]
      rw [execStd, hget 6 (by omega), show quadLogPrefix.getD 6 .reject = .mul qN2 qN qN from rfl]
      change execStd P (t_rem + 1 + 1 + 1 + 1 + 1) 7 s7 = _
      rw [execStd, hget 7 (by omega), show quadLogPrefix.getD 7 .reject = .add qBaseB qOne qN2 from rfl]
      change execStd P (t_rem + 1 + 1 + 1 + 1) 8 s8 = _
      rw [execStd, hget 8 (by omega), show quadLogPrefix.getD 8 .reject = .add qBaseOut qBaseB qN2 from rfl]
      change execStd P (t_rem + 1 + 1 + 1) 9 s9 = _
      rw [execStd, hget 9 (by omega), show quadLogPrefix.getD 9 .reject = .add qN1 qN qOne from rfl]
      change execStd P (t_rem + 1 + 1) 10 s10 = _
      rw [execStd, hget 10 (by omega), show quadLogPrefix.getD 10 .reject = .const qL 1 from rfl]
      change execStd P (t_rem + 1) 11 s11 = _
      rw [execStd, hget 11 (by omega), show quadLogPrefix.getD 11 .reject = .const qP 2 from rfl]
    · have ho1 : BitVec.ofNat W 1 = BitVec.ofInt W 1 := rfl
      have hs7_N2 : s7 qN2 = BitVec.ofInt W ((n * n : ℕ) : Int) := by
        dsimp [s7, s4]; simp only [show qN ≠ qCond by decide, ↓reduceIte, hs3_N, ← BitVec.ofInt_mul]
      have hs8_B : s8 qBaseB = BitVec.ofInt W ((1 + n * n : ℕ) : Int) := by
        dsimp [s8]; rw [hs7_N2]
        have h1 : s7 qOne = BitVec.ofInt W 1 := by
          dsimp [s7, s4, s3, s2]
          simp only [show qOne ≠ qN2 by decide, show qOne ≠ qCond by decide,
            show qOne ≠ qN by decide, ↓reduceIte, ho1]
        rw [h1, ← BitVec.ofInt_add]
        congr 1
      have hs9_O : s9 qBaseOut = BitVec.ofInt W ((1 + 2 * n * n : ℕ) : Int) := by
        dsimp [s9]; rw [hs8_B]
        have hN2 : s8 qN2 = BitVec.ofInt W ((n * n : ℕ) : Int) := by
          dsimp [s8]; simp [show qN2 ≠ qBaseB by decide, hs7_N2]
        rw [hN2, ← BitVec.ofInt_add]
        congr 1; push_cast; ring
      have hs10_N1 : s10 qN1 = BitVec.ofInt W ((n + 1 : ℕ) : Int) := by
        dsimp [s10]
        have hN : s9 qN = BitVec.ofInt W (n : Int) := by
          dsimp [s9, s8, s7, s4]
          simp [show qN ≠ qBaseOut by decide, show qN ≠ qBaseB by decide,
            show qN ≠ qN2 by decide, show qN ≠ qCond by decide, hs3_N]
        have h1 : s9 qOne = BitVec.ofInt W 1 := by
          dsimp [s9, s8, s7, s4, s3, s2]
          simp only [show qOne ≠ qBaseOut by decide, show qOne ≠ qBaseB by decide,
            show qOne ≠ qN2 by decide, show qOne ≠ qCond by decide,
            show qOne ≠ qN by decide, ↓reduceIte, ho1]
        rw [hN, h1, ← BitVec.ofInt_add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [s12, s11, s10, s9, s8, s7, s4, s3]
        simp [show qZero ≠ qP by decide, show qZero ≠ qL by decide, show qZero ≠ qN1 by decide,
          show qZero ≠ qBaseOut by decide, show qZero ≠ qBaseB by decide,
          show qZero ≠ qN2 by decide, show qZero ≠ qCond by decide, show qZero ≠ qN by decide,
          hs2_z]
      · dsimp [s12, s11, s10, s9, s8, s7, s4, s3, s2]
        simp only [show qOne ≠ qP by decide, show qOne ≠ qL by decide, show qOne ≠ qN1 by decide,
          show qOne ≠ qBaseOut by decide, show qOne ≠ qBaseB by decide,
          show qOne ≠ qN2 by decide, show qOne ≠ qCond by decide,
          show qOne ≠ qN by decide, ↓reduceIte, ho1]
      · dsimp [s12, s11, s10, s9, s8, s7, s4]
        simp [show qN ≠ qP by decide, show qN ≠ qL by decide, show qN ≠ qN1 by decide,
          show qN ≠ qBaseOut by decide, show qN ≠ qBaseB by decide,
          show qN ≠ qN2 by decide, show qN ≠ qCond by decide, hs3_N]
      · dsimp [s12, s11, s10, s9, s8]
        simp [show qN2 ≠ qP by decide, show qN2 ≠ qL by decide, show qN2 ≠ qN1 by decide,
          show qN2 ≠ qBaseOut by decide, show qN2 ≠ qBaseB by decide, hs7_N2]
      · dsimp [s12, s11, s10, s9]
        simp [show qBaseB ≠ qP by decide, show qBaseB ≠ qL by decide, show qBaseB ≠ qN1 by decide,
          show qBaseB ≠ qBaseOut by decide, hs8_B]
      · dsimp [s12, s11, s10]
        simp [show qBaseOut ≠ qP by decide, show qBaseOut ≠ qL by decide,
          show qBaseOut ≠ qN1 by decide, hs9_O]
      · dsimp [s12, s11]
        simp [show qN1 ≠ qP by decide, show qN1 ≠ qL by decide, hs10_N1]
    · refine ⟨?_, rfl⟩
      dsimp [s12, s11]; simp only [show qL ≠ qP by decide, ↓reduceIte]
    · intro a ha
      dsimp [s12, s11, s10, s9, s8, s7, s4, s3, s2, s1]
      simp [show a ≠ qP by unfold qP; omega, show a ≠ qL by unfold qL; omega,
        show a ≠ qN1 by unfold qN1; omega, show a ≠ qBaseOut by unfold qBaseOut; omega,
        show a ≠ qBaseB by unfold qBaseB; omega, show a ≠ qN2 by unfold qN2; omega,
        show a ≠ qCond by unfold qCond; omega, show a ≠ qN by unfold qN; omega,
        show a ≠ qOne by unfold qOne; omega, show a ≠ qZero by unfold qZero; omega]
  -- Loop at `pc = 12 .. 18` advances `curL` from `L - rem` to `L = Nat.log2 n + 1` in `5 * rem + 4` steps.
  let LogInv (curL : ℕ) (m : Int → BitVec W) : Prop :=
    m qZero = BitVec.ofInt W 0 ∧
    m qOne = BitVec.ofInt W 1 ∧
    m qN = BitVec.ofInt W (n : Int) ∧
    m qN2 = BitVec.ofInt W ((n * n : ℕ) : Int) ∧
    m qBaseB = BitVec.ofInt W ((1 + n * n : ℕ) : Int) ∧
    m qBaseOut = BitVec.ofInt W ((1 + 2 * n * n : ℕ) : Int) ∧
    m qN1 = BitVec.ofInt W ((n + 1 : ℕ) : Int) ∧
    m qL = BitVec.ofInt W (curL : Int) ∧
    m qP = BitVec.ofInt W ((2 ^ curL : ℕ) : Int) ∧
    (∀ a : Int, 0 ≤ a → m a = m₀ a)
  have hlog_iter : ∀ (rem : ℕ), rem ≤ Nat.log2 n →
      ∀ m : Int → BitVec W, LogInv (L - rem) m →
      ∃ m₁₉ : Int → BitVec W,
        LogInv L m₁₉ ∧
        ∀ t_rem : ℕ, execStd P ((5 * rem + 4) + t_rem) 12 m = execStd P t_rem 19 m₁₉ := by
    intro rem
    induction rem with
    | zero =>
      intro _ m hinv
      rw [Nat.sub_zero] at hinv
      rcases hinv with ⟨hz, h1, hN, hN2, hBB, hBO, hN1, hL, hP, hmem⟩
      let m_c1 : Int → BitVec W := fun x => if x = qCond then m qP - m qN1 else m x
      let m_c2 : Int → BitVec W := fun x => if x = qCond then m_c1 qZero - m_c1 qOne else m_c1 x
      have hc1_toInt : (m_c1 qCond).toInt = ((2 ^ L : ℕ) : Int) - ((n + 1 : ℕ) : Int) := by
        change (m qP - m qN1).toInt = _
        rw [hP, hN1, ← bitvec_ofInt_sub]
        apply toInt_ofInt_of_two_mul_le
        have : (((2 ^ L : ℕ) : Int) - ((n + 1 : ℕ) : Int)).natAbs ≤ 2 ^ L := by omega
        omega
      have hc2_toInt : (m_c2 qCond).toInt = -1 := by
        dsimp [m_c2, m_c1]
        simp only [↓reduceIte, show qZero ≠ qCond by decide, show qOne ≠ qCond by decide, hz, h1,
          ← bitvec_ofInt_sub, zero_sub, hneg1_toInt]
      have hinv2 : LogInv L m_c2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [m_c2, m_c1]; simp [show qZero ≠ qCond by decide, hz]
        · dsimp [m_c2, m_c1]; simp [show qOne ≠ qCond by decide, h1]
        · dsimp [m_c2, m_c1]; simp [show qN ≠ qCond by decide, hN]
        · dsimp [m_c2, m_c1]; simp [show qN2 ≠ qCond by decide, hN2]
        · dsimp [m_c2, m_c1]; simp [show qBaseB ≠ qCond by decide, hBB]
        · dsimp [m_c2, m_c1]; simp [show qBaseOut ≠ qCond by decide, hBO]
        · dsimp [m_c2, m_c1]; simp [show qN1 ≠ qCond by decide, hN1]
        · dsimp [m_c2, m_c1]; simp [show qL ≠ qCond by decide, hL]
        · dsimp [m_c2, m_c1]; simp [show qP ≠ qCond by decide, hP]
        · intro a ha; dsimp [m_c2, m_c1]; simp [show a ≠ qCond by unfold qCond; omega, hmem a ha]
      refine ⟨m_c2, hinv2, fun t_rem => ?_⟩
      have ht : (5 * 0 + 4) + t_rem = t_rem + 1 + 1 + 1 + 1 := by omega
      rw [ht, execStd, hget 12 (by omega),
        show quadLogPrefix.getD 12 .reject = .sub qCond qP qN1 from rfl]
      change execStd P (t_rem + 1 + 1 + 1) 13 m_c1 = _
      rw [execStd, hget 13 (by omega),
        show quadLogPrefix.getD 13 .reject = .bltz qCond 16 from rfl]
      dsimp only
      rw [hc1_toInt]
      simp only [eq_false (by omega : ¬ (((2 ^ L : ℕ) : Int) - ((n + 1 : ℕ) : Int) < 0)),
        ↓reduceIte]
      rw [execStd, hget 14 (by omega),
        show quadLogPrefix.getD 14 .reject = .sub qCond qZero qOne from rfl]
      change execStd P (t_rem + 1) 15 m_c2 = _
      rw [execStd, hget 15 (by omega),
        show quadLogPrefix.getD 15 .reject = .bltz qCond 19 from rfl]
      dsimp only
      rw [hc2_toInt]
      simp only [eq_true (by omega : (-1 : Int) < 0), ↓reduceIte]
    | succ rem' ih =>
      intro hrem_le m hinv
      set curL := L - (rem' + 1)
      have hcurL_le : curL ≤ Nat.log2 n := by dsimp [curL, L]; omega
      have h2cur_le : 2 ^ curL ≤ n :=
        le_trans (Nat.pow_le_pow_right (by omega) hcurL_le) h2_log_le
      have hcur_int : ((2 ^ curL : ℕ) : Int) ≤ (n : Int) := Int.ofNat_le.mpr h2cur_le
      have hcur_nn : (0 : Int) ≤ ((2 ^ curL : ℕ) : Int) := Int.natCast_nonneg _
      rcases hinv with ⟨hz, h1, hN, hN2, hBB, hBO, hN1, hL, hP, hmem⟩
      let m_c1 : Int → BitVec W := fun x => if x = qCond then m qP - m qN1 else m x
      let m_L1 : Int → BitVec W := fun x => if x = qL then m_c1 qL + m_c1 qOne else m_c1 x
      let m_P1 : Int → BitVec W := fun x => if x = qP then m_L1 qP + m_L1 qP else m_L1 x
      have hc1_toInt : (m_c1 qCond).toInt = ((2 ^ curL : ℕ) : Int) - ((n + 1 : ℕ) : Int) := by
        change (m qP - m qN1).toInt = _
        rw [hP, hN1, ← bitvec_ofInt_sub]
        apply toInt_ofInt_of_two_mul_le
        have hn_le_2L : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
        have : (((2 ^ curL : ℕ) : Int) - ((n + 1 : ℕ) : Int)).natAbs ≤ n + 1 := by omega
        omega
      have hc1_neg : ((2 ^ curL : ℕ) : Int) - ((n + 1 : ℕ) : Int) < 0 := by omega
      have hP1_cond : (m_P1 qCond).toInt < 0 := by
        have hP1_eq : m_P1 qCond = m_c1 qCond := by
          dsimp [m_P1, m_L1]
          simp [show qCond ≠ qP by decide, show qCond ≠ qL by decide]
        rw [hP1_eq, hc1_toInt]
        exact hc1_neg
      have hnext_L : curL + 1 = L - rem' := by dsimp [curL, L]; omega
      have hinv_next : LogInv (L - rem') m_P1 := by
        rw [← hnext_L]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [m_P1, m_L1, m_c1]
          simp [show qZero ≠ qP by decide, show qZero ≠ qL by decide, show qZero ≠ qCond by decide, hz]
        · dsimp [m_P1, m_L1, m_c1]
          simp [show qOne ≠ qP by decide, show qOne ≠ qL by decide, show qOne ≠ qCond by decide, h1]
        · dsimp [m_P1, m_L1, m_c1]
          simp [show qN ≠ qP by decide, show qN ≠ qL by decide, show qN ≠ qCond by decide, hN]
        · dsimp [m_P1, m_L1, m_c1]
          simp [show qN2 ≠ qP by decide, show qN2 ≠ qL by decide, show qN2 ≠ qCond by decide, hN2]
        · dsimp [m_P1, m_L1, m_c1]
          simp [show qBaseB ≠ qP by decide, show qBaseB ≠ qL by decide,
            show qBaseB ≠ qCond by decide, hBB]
        · dsimp [m_P1, m_L1, m_c1]
          simp [show qBaseOut ≠ qP by decide, show qBaseOut ≠ qL by decide,
            show qBaseOut ≠ qCond by decide, hBO]
        · dsimp [m_P1, m_L1, m_c1]
          simp [show qN1 ≠ qP by decide, show qN1 ≠ qL by decide, show qN1 ≠ qCond by decide, hN1]
        · dsimp [m_P1, m_L1, m_c1]
          simp only [show qL ≠ qP by decide, ↓reduceIte, show qL ≠ qCond by decide,
            show qOne ≠ qCond by decide, hL, h1, ← BitVec.ofInt_add]
        · dsimp [m_P1, m_L1, m_c1]
          simp only [↓reduceIte, show qP ≠ qL by decide, show qP ≠ qCond by decide, hP,
            ← BitVec.ofInt_add]
          congr 1; rw [pow_succ]; push_cast; ring
        · intro a ha
          dsimp [m_P1, m_L1, m_c1]
          simp [show a ≠ qP by unfold qP; omega, show a ≠ qL by unfold qL; omega,
            show a ≠ qCond by unfold qCond; omega, hmem a ha]
      obtain ⟨m₁₉, hinv19, hih⟩ := ih (Nat.le_of_succ_le hrem_le) m_P1 hinv_next
      refine ⟨m₁₉, hinv19, fun t_rem => ?_⟩
      have ht : (5 * (rem' + 1) + 4) + t_rem = ((5 * rem' + 4) + t_rem) + 1 + 1 + 1 + 1 + 1 := by
        omega
      rw [ht, execStd, hget 12 (by omega),
        show quadLogPrefix.getD 12 .reject = .sub qCond qP qN1 from rfl]
      change execStd P (((5 * rem' + 4) + t_rem) + 1 + 1 + 1 + 1) 13 m_c1 = _
      rw [execStd, hget 13 (by omega),
        show quadLogPrefix.getD 13 .reject = .bltz qCond 16 from rfl]
      dsimp only
      rw [hc1_toInt]
      simp only [eq_true hc1_neg, ↓reduceIte]
      rw [execStd, hget 16 (by omega),
        show quadLogPrefix.getD 16 .reject = .add qL qL qOne from rfl]
      change execStd P (((5 * rem' + 4) + t_rem) + 1 + 1) 17 m_L1 = _
      rw [execStd, hget 17 (by omega),
        show quadLogPrefix.getD 17 .reject = .add qP qP qP from rfl]
      change execStd P (((5 * rem' + 4) + t_rem) + 1) 18 m_P1 = _
      rw [execStd, hget 18 (by omega),
        show quadLogPrefix.getD 18 .reject = .bltz qCond 12 from rfl]
      dsimp only
      simp only [eq_true hP1_cond, ↓reduceIte]
      exact hih t_rem
  have hinit_log : LogInv (L - Nat.log2 n) m₁₂ := by
    have hL1 : L - Nat.log2 n = 1 := by dsimp [L]; omega
    rw [hL1]
    exact ⟨hm12_regs.1, hm12_regs.2.1, hm12_regs.2.2.1, hm12_regs.2.2.2.1,
      hm12_regs.2.2.2.2.1, hm12_regs.2.2.2.2.2.1, hm12_regs.2.2.2.2.2.2,
      hm12_LP.1, by simpa using hm12_LP.2, hm12_mem⟩
  obtain ⟨m₁₉, hinv19, hrun_log⟩ := hlog_iter (Nat.log2 n) le_rfl m₁₂ hinit_log
  refine ⟨m₁₉, fun t_rem => ?_, hinv19.1, hinv19.2.1, hinv19.2.2.1, hinv19.2.2.2.1,
    hinv19.2.2.2.2.1, hinv19.2.2.2.2.2.1, hinv19.2.2.2.2.2.2.2.1, hinv19.2.2.2.2.2.2.2.2.2⟩
  have ht : (15 + 5 * Nat.log2 n) + t_rem = 11 + ((5 * Nat.log2 n + 4) + t_rem) := by omega
  rw [ht, hstep11, hrun_log]

/-! ### Modular Straight-Line & Loop Verification of `uniformQuadraticMatMulProg` -/

private def qUpd {W : ℕ} (s : Int → BitVec W) (r : Int) (v : BitVec W) : Int → BitVec W :=
  fun x => if x = r then v else s x

@[simp]
private lemma qUpd_same {W : ℕ} (s : Int → BitVec W) (r : Int) (v : BitVec W) :
    qUpd s r v r = v := by
  simp [qUpd]

private lemma qUpd_ne {W : ℕ} (s : Int → BitVec W) (r : Int) (v : BitVec W) (x : Int) (h : x ≠ r) :
    qUpd s r v x = s x := by
  simp [qUpd, h]

local macro "q_upd" : tactic =>
  `(tactic| ((try simp +zetaDelta (discharger := q_omega) only [qUpd_same, qUpd_ne]); try rfl))

private lemma sl_nil {W : ℕ} (s : Int → BitVec W) :
    runStraightLine [] s = some s := rfl

private lemma sl_const {W : ℕ} (i : Int) (c : ℕ) (rest : List StdInstr)
    (s s_f : Int → BitVec W)
    (h : runStraightLine rest (qUpd s i (BitVec.ofNat W c)) = some s_f) :
    runStraightLine (.const i c :: rest) s = some s_f := h

private lemma sl_add {W : ℕ} (i j k : Int) (v : BitVec W) (rest : List StdInstr)
    (s s_f : Int → BitVec W) (hv : s j + s k = v)
    (h : runStraightLine rest (qUpd s i v) = some s_f) :
    runStraightLine (.add i j k :: rest) s = some s_f := by
  dsimp only [runStraightLine, stepStraightLine]
  rw [hv]; exact h

private lemma sl_sub {W : ℕ} (i j k : Int) (v : BitVec W) (rest : List StdInstr)
    (s s_f : Int → BitVec W) (hv : s j - s k = v)
    (h : runStraightLine rest (qUpd s i v) = some s_f) :
    runStraightLine (.sub i j k :: rest) s = some s_f := by
  dsimp only [runStraightLine, stepStraightLine]
  rw [hv]; exact h

private lemma sl_mul {W : ℕ} (i j k : Int) (v : BitVec W) (rest : List StdInstr)
    (s s_f : Int → BitVec W) (hv : s j * s k = v)
    (h : runStraightLine rest (qUpd s i v) = some s_f) :
    runStraightLine (.mul i j k :: rest) s = some s_f := by
  dsimp only [runStraightLine, stepStraightLine]
  rw [hv]; exact h

private lemma sl_shl {W : ℕ} (i j k : Int) (v : BitVec W) (rest : List StdInstr)
    (s s_f : Int → BitVec W) (hv : s j <<< (s k).toNat = v)
    (h : runStraightLine rest (qUpd s i v) = some s_f) :
    runStraightLine (.shl i j k :: rest) s = some s_f := by
  dsimp only [runStraightLine, stepStraightLine]
  rw [hv]; exact h

private lemma sl_shr {W : ℕ} (i j k : Int) (v : BitVec W) (rest : List StdInstr)
    (s s_f : Int → BitVec W) (hv : s j >>> (s k).toNat = v)
    (h : runStraightLine rest (qUpd s i v) = some s_f) :
    runStraightLine (.shr i j k :: rest) s = some s_f := by
  dsimp only [runStraightLine, stepStraightLine]
  rw [hv]; exact h

private lemma sl_bitAnd {W : ℕ} (i j k : Int) (v : BitVec W) (rest : List StdInstr)
    (s s_f : Int → BitVec W) (hv : (s j &&& s k) = v)
    (h : runStraightLine rest (qUpd s i v) = some s_f) :
    runStraightLine (.bitAnd i j k :: rest) s = some s_f := by
  dsimp only [runStraightLine, stepStraightLine]
  rw [hv]; exact h

private lemma sl_load {W : ℕ} (i j a : Int) (v : BitVec W) (rest : List StdInstr)
    (s s_f : Int → BitVec W) (ha : (s j).toInt = a) (hv : s a = v)
    (h : runStraightLine rest (qUpd s i v) = some s_f) :
    runStraightLine (.load i j :: rest) s = some s_f := by
  dsimp only [runStraightLine, stepStraightLine]
  rw [ha, hv]; exact h

private lemma sl_store {W : ℕ} (i j a : Int) (v : BitVec W) (rest : List StdInstr)
    (s s_f : Int → BitVec W) (ha : (s i).toInt = a) (hv : s j = v)
    (h : runStraightLine rest (qUpd s a v) = some s_f) :
    runStraightLine (.store i j :: rest) s = some s_f := by
  dsimp only [runStraightLine, stepStraightLine]
  rw [ha, hv]; exact h

private lemma bitvec_ofNat_sub_one {W A : ℕ} (hA : 1 ≤ A) :
    BitVec.ofNat W A - BitVec.ofNat W 1 = BitVec.ofNat W (A - 1) :=
  sub_eq_iff_eq_add.mpr (by rw [← BitVec.ofNat_add, Nat.sub_add_cancel hA])

private structure QuadConsts (W n κ : ℕ) (m₀ m : Int → BitVec W) : Prop where
  z : m qZero = BitVec.ofInt W 0
  one : m qOne = BitVec.ofInt W 1
  vN : m qN = BitVec.ofInt W (n : Int)
  vN2 : m qN2 = BitVec.ofInt W ((n * n : ℕ) : Int)
  vBB : m qBaseB = BitVec.ofInt W ((1 + n * n : ℕ) : Int)
  vBO : m qBaseOut = BitVec.ofInt W ((1 + 2 * n * n : ℕ) : Int)
  vM : m qM = BitVec.ofInt W ((2 ^ (κ * (Nat.log2 n + 1)) : ℕ) : Int)
  vS : m qS = BitVec.ofInt W (((2 * κ + 1) * (Nat.log2 n + 1) + 3 : ℕ) : Int)
  vRadix : m qRadix = BitVec.ofNat W (2 ^ ((2 * κ + 1) * (Nat.log2 n + 1) + 3))
  vMask : m qMask = BitVec.ofNat W (2 ^ ((2 * κ + 1) * (Nat.log2 n + 1) + 3) - 1)
  vShift : m qShift = BitVec.ofNat W ((n - 1) * ((2 * κ + 1) * (Nat.log2 n + 1) + 3))
  vNM2 : m qNM2 = BitVec.ofInt W ((n * (2 ^ (κ * (Nat.log2 n + 1))) ^ 2 : ℕ) : Int)
  inMem : ∀ a : Int, 0 ≤ a → a ≤ ((2 * n * n : ℕ) : Int) → m a = m₀ a

private lemma QuadConsts.of_eq_on {W n κ : ℕ} {m₀ m m' : Int → BitVec W}
    (hc : QuadConsts W n κ m₀ m)
    (heq : ∀ a : Int, -16 ≤ a → a ≠ qCond → a ≤ ((2 * n * n : ℕ) : Int) → m' a = m a) :
    QuadConsts W n κ m₀ m' where
  z := (heq qZero (by q_omega) (by decide) (by q_omega)).trans hc.z
  one := (heq qOne (by q_omega) (by decide) (by q_omega)).trans hc.one
  vN := (heq qN (by q_omega) (by decide) (by q_omega)).trans hc.vN
  vN2 := (heq qN2 (by q_omega) (by decide) (by q_omega)).trans hc.vN2
  vBB := (heq qBaseB (by q_omega) (by decide) (by q_omega)).trans hc.vBB
  vBO := (heq qBaseOut (by q_omega) (by decide) (by q_omega)).trans hc.vBO
  vM := (heq qM (by q_omega) (by decide) (by q_omega)).trans hc.vM
  vS := (heq qS (by q_omega) (by decide) (by q_omega)).trans hc.vS
  vRadix := (heq qRadix (by q_omega) (by decide) (by q_omega)).trans hc.vRadix
  vMask := (heq qMask (by q_omega) (by decide) (by q_omega)).trans hc.vMask
  vShift := (heq qShift (by q_omega) (by decide) (by q_omega)).trans hc.vShift
  vNM2 := (heq qNM2 (by q_omega) (by decide) (by q_omega)).trans hc.vNM2
  inMem a ha0 hale := (heq a (by omega) (by q_omega) hale).trans (hc.inMem a ha0 hale)

private lemma QuadConsts.upd {W n κ : ℕ} {m₀ m : Int → BitVec W}
    (hc : QuadConsts W n κ m₀ m) (r : Int) (v : BitVec W)
    (hr : r ≤ -17 ∨ r = qCond ∨ ((1 + 2 * n * n : ℕ) : Int) ≤ r) :
    QuadConsts W n κ m₀ (qUpd m r v) :=
  hc.of_eq_on fun a ha1 hne ha2 => qUpd_ne m r v a (by q_omega)

private lemma runStraightLine_quadParamSetup {W n κ : ℕ}
    (hn_pos : 0 < n) (hS_lt_W : (2 * κ + 1) * (Nat.log2 n + 1) + 3 < W)
    (m₀ m₁₉ : Int → BitVec W)
    (hz : m₁₉ qZero = BitVec.ofInt W 0)
    (h1 : m₁₉ qOne = BitVec.ofInt W 1)
    (hN : m₁₉ qN = BitVec.ofInt W (n : Int))
    (hN2 : m₁₉ qN2 = BitVec.ofInt W ((n * n : ℕ) : Int))
    (hBB : m₁₉ qBaseB = BitVec.ofInt W ((1 + n * n : ℕ) : Int))
    (hBO : m₁₉ qBaseOut = BitVec.ofInt W ((1 + 2 * n * n : ℕ) : Int))
    (hL : m₁₉ qL = BitVec.ofInt W ((Nat.log2 n + 1 : ℕ) : Int))
    (hmem : ∀ a : Int, 0 ≤ a → m₁₉ a = m₀ a) :
    ∃ m₃₂ : Int → BitVec W,
      runStraightLine (quadParamSetup κ) m₁₉ = some m₃₂ ∧
      QuadConsts W n κ m₀ m₃₂ := by
  let L : ℕ := Nat.log2 n + 1
  let M : ℕ := 2 ^ (κ * L)
  let S : ℕ := (2 * κ + 1) * L + 3
  have hkL_lt_W : κ * L < W := lt_of_lt_of_le (by dsimp [L]; nlinarith) hS_lt_W.le
  have ho_eq : ∀ c : ℕ, BitVec.ofInt W (c : Int) = BitVec.ofNat W c := fun _ => rfl
  have ho1 : BitVec.ofInt W 1 = BitVec.ofNat W 1 := rfl
  let s1 := qUpd m₁₉ qTmp (BitVec.ofNat W κ)
  let s2 := qUpd s1 qTmp (BitVec.ofNat W (κ * L))
  let s3 := qUpd s2 qM (BitVec.ofNat W M)
  let s4 := qUpd s3 qTmp (BitVec.ofNat W (2 * κ + 1))
  let s5 := qUpd s4 qS (BitVec.ofNat W ((2 * κ + 1) * L))
  let s6 := qUpd s5 qTmp (BitVec.ofNat W 3)
  let s7 := qUpd s6 qS (BitVec.ofNat W S)
  let s8 := qUpd s7 qRadix (BitVec.ofNat W (2 ^ S))
  let s9 := qUpd s8 qMask (BitVec.ofNat W (2 ^ S - 1))
  let s10 := qUpd s9 qTmp (BitVec.ofNat W (n - 1))
  let s11 := qUpd s10 qShift (BitVec.ofNat W ((n - 1) * S))
  let s12 := qUpd s11 qTmp (BitVec.ofNat W (M ^ 2))
  let s13 := qUpd s12 qNM2 (BitVec.ofNat W (n * M ^ 2))
  refine ⟨s13, ?_, ?_⟩
  · unfold quadParamSetup
    apply sl_const
    apply sl_mul _ _ _ (BitVec.ofNat W (κ * L))
    · q_upd; rw [hL, ho_eq, ← BitVec.ofNat_mul]
    apply sl_shl _ _ _ (BitVec.ofNat W M)
    · q_upd; rw [h1, ← ho_eq, shl_one_eq_ofNat hkL_lt_W]
    apply sl_const
    apply sl_mul _ _ _ (BitVec.ofNat W ((2 * κ + 1) * L))
    · q_upd; rw [hL, ho_eq, ← BitVec.ofNat_mul]
    apply sl_const
    apply sl_add _ _ _ (BitVec.ofNat W S)
    · q_upd; rw [← BitVec.ofNat_add]
    apply sl_shl _ _ _ (BitVec.ofNat W (2 ^ S))
    · q_upd; rw [h1, ← ho_eq, shl_one_eq_ofNat hS_lt_W]
    apply sl_sub _ _ _ (BitVec.ofNat W (2 ^ S - 1))
    · q_upd; rw [h1, ho1, bitvec_ofNat_sub_one Nat.one_le_two_pow]
    apply sl_sub _ _ _ (BitVec.ofNat W (n - 1))
    · q_upd; rw [hN, ho_eq, h1, ho1, bitvec_ofNat_sub_one hn_pos]
    apply sl_mul _ _ _ (BitVec.ofNat W ((n - 1) * S))
    · q_upd; rw [← BitVec.ofNat_mul]
    apply sl_mul _ _ _ (BitVec.ofNat W (M ^ 2))
    · q_upd; rw [← BitVec.ofNat_mul, sq]
    apply sl_mul _ _ _ (BitVec.ofNat W (n * M ^ 2))
    · q_upd; rw [hN, ho_eq, ← BitVec.ofNat_mul]
    exact sl_nil s13
  · have hpres : ∀ r : Int, r ≠ qTmp → r ≠ qM → r ≠ qS → r ≠ qRadix →
        r ≠ qMask → r ≠ qShift → r ≠ qNM2 → s13 r = m₁₉ r :=
      fun _ _ _ _ _ _ _ _ => by q_upd
    refine
      { z := (hpres qZero (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans hz
        one := (hpres qOne (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans h1
        vN := (hpres qN (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans hN
        vN2 := (hpres qN2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans hN2
        vBB := (hpres qBaseB (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans hBB
        vBO := (hpres qBaseOut (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans hBO
        vM := by q_upd
        vS := by q_upd
        vRadix := by q_upd
        vMask := by q_upd
        vShift := by q_upd
        vNM2 := by q_upd
        inMem := fun a ha0 _ =>
          (hpres a (by q_omega) (by q_omega) (by q_omega) (by q_omega)
            (by q_omega) (by q_omega) (by q_omega)).trans (hmem a ha0) }

private lemma step_quadRowInnerBody {W n κ : ℕ}
    {A B : Fin n → Fin n → Int}
    (hAddrW : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W)
    (m : Int → BitVec W)
    (hc : QuadConsts W n κ (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) m)
    {i k : ℕ} (hi : i < n) (hk : k < n)
    (hM_ge : (A ⟨i, hi⟩ ⟨k, hk⟩).natAbs ≤ 2 ^ (κ * (Nat.log2 n + 1)))
    (hmI : m qI = BitVec.ofInt W (i : Int))
    (hmK : m qK = BitVec.ofInt W (k : Int))
    {packVal sumVal powVal : ℕ}
    (hmPack : m qPack = BitVec.ofNat W packVal)
    (hmSum : m qSum = BitVec.ofNat W sumVal)
    (hmPow : m qPow = BitVec.ofNat W powVal) :
    let M : ℕ := 2 ^ (κ * (Nat.log2 n + 1))
    let R : ℕ := 2 ^ ((2 * κ + 1) * (Nat.log2 n + 1) + 3)
    let x_ik : ℕ := (A ⟨i, hi⟩ ⟨k, hk⟩ + (M : Int)).toNat
    ∃ m' : Int → BitVec W,
      runStraightLine quadRowInnerBody m = some m' ∧
      QuadConsts W n κ (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) m' ∧
      m' qPack = BitVec.ofNat W (packVal + x_ik * powVal) ∧
      m' qSum = BitVec.ofNat W (sumVal + x_ik) ∧
      m' qPow = BitVec.ofNat W (powVal * R) ∧
      (∀ a : Int, (a ≤ -100 ∨ -19 ≤ a) → m' a = m a) := by
  intro M R x_ik
  have ho_eq : ∀ c : ℕ, BitVec.ofInt W (c : Int) = BitVec.ofNat W c := fun _ => rfl
  have ho1 : BitVec.ofInt W 1 = BitVec.ofNat W 1 := rfl
  have hM_abs : (A ⟨i, hi⟩ ⟨k, hk⟩).natAbs ≤ M := hM_ge
  have hik_le : 1 + (i * n + k) ≤ n * n := by
    have hlt : i * n + k < n * n := by
      calc
        i * n + k < i * n + n := Nat.add_lt_add_left hk (i * n)
        _ = (i + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hi
    omega
  have haddr_toInt : (BitVec.ofNat W (1 + (i * n + k))).toInt = ((1 + (i * n + k) : ℕ) : Int) := by
    rw [← ho_eq]
    apply toInt_ofInt_of_two_mul_le
    rw [Int.natAbs_natCast, sq] at *
    omega
  have hload_A : m (((1 + (i * n + k) : ℕ) : Int)) = BitVec.ofInt W (A ⟨i, hi⟩ ⟨k, hk⟩) := by
    rw [hc.inMem _ (Int.natCast_nonneg _) (Int.ofNat_le.mpr (by rw [Nat.mul_assoc]; omega))]
    exact loadWords_input_A A B ⟨i, hi⟩ ⟨k, hk⟩
  have hx_cast : BitVec.ofInt W (A ⟨i, hi⟩ ⟨k, hk⟩) + m qM = BitVec.ofNat W x_ik := by
    rw [hc.vM]
    change BitVec.ofInt W (A ⟨i, hi⟩ ⟨k, hk⟩) + BitVec.ofInt W (M : Int) = BitVec.ofNat W x_ik
    rw [← BitVec.ofInt_add]
    have hnn : 0 ≤ A ⟨i, hi⟩ ⟨k, hk⟩ + (M : Int) := by omega
    have htoNat : ((x_ik : ℕ) : Int) = A ⟨i, hi⟩ ⟨k, hk⟩ + (M : Int) := Int.toNat_of_nonneg hnn
    rw [← htoNat]; rfl
  let s1 := qUpd m qAddr (BitVec.ofNat W (i * n))
  let s2 := qUpd s1 qAddr (BitVec.ofNat W (i * n + k))
  let s3 := qUpd s2 qAddr (BitVec.ofNat W (1 + (i * n + k)))
  let s4 := qUpd s3 qVal (BitVec.ofInt W (A ⟨i, hi⟩ ⟨k, hk⟩))
  let s5 := qUpd s4 qVal (BitVec.ofNat W x_ik)
  let s6 := qUpd s5 qSum (BitVec.ofNat W (sumVal + x_ik))
  let s7 := qUpd s6 qTmp (BitVec.ofNat W (x_ik * powVal))
  let s8 := qUpd s7 qPack (BitVec.ofNat W (packVal + x_ik * powVal))
  let s9 := qUpd s8 qPow (BitVec.ofNat W (powVal * R))
  have hpres : ∀ a : Int, (a ≤ -100 ∨ -19 ≤ a) → s9 a = m a := fun _ _ => by q_upd
  refine ⟨s9, ?_, hc.of_eq_on (fun a ha1 _ _ => hpres a (Or.inr (by omega))), ?_, ?_, ?_, hpres⟩
  · unfold quadRowInnerBody
    apply sl_mul _ _ _ (BitVec.ofNat W (i * n))
    · rw [hmI, hc.vN, ho_eq, ho_eq, ← BitVec.ofNat_mul]
    apply sl_add _ _ _ (BitVec.ofNat W (i * n + k))
    · q_upd; rw [hmK, ho_eq, ← BitVec.ofNat_add]
    apply sl_add _ _ _ (BitVec.ofNat W (1 + (i * n + k)))
    · q_upd; rw [hc.one, ho1, ← BitVec.ofNat_add]
    apply sl_load _ _ (((1 + (i * n + k) : ℕ) : Int)) (BitVec.ofInt W (A ⟨i, hi⟩ ⟨k, hk⟩))
    · q_upd; exact haddr_toInt
    · q_upd; exact hload_A
    apply sl_add _ _ _ (BitVec.ofNat W x_ik)
    · q_upd; exact hx_cast
    apply sl_add _ _ _ (BitVec.ofNat W (sumVal + x_ik))
    · q_upd; rw [hmSum, ← BitVec.ofNat_add]
    apply sl_mul _ _ _ (BitVec.ofNat W (x_ik * powVal))
    · q_upd; rw [hmPow, ← BitVec.ofNat_mul]
    apply sl_add _ _ _ (BitVec.ofNat W (packVal + x_ik * powVal))
    · q_upd; rw [hmPack, ← BitVec.ofNat_add]
    apply sl_mul _ _ _ (BitVec.ofNat W (powVal * R))
    · q_upd; rw [hmPow, hc.vRadix, ← BitVec.ofNat_mul]
    exact sl_nil s9
  · q_upd
  · q_upd
  · q_upd

private lemma step_quadRowStoreTail {W n κ : ℕ} {m₀ : Int → BitVec W}
    (hScratchW : 2 * (100 + 4 * n + 1) ≤ 2 ^ W)
    (m : Int → BitVec W) (hc : QuadConsts W n κ m₀ m)
    {i : ℕ} (hi : i < n) (hmI : m qI = BitVec.ofInt W (i : Int)) :
    ∃ m' : Int → BitVec W,
      runStraightLine quadRowStoreTail m = some m' ∧
      QuadConsts W n κ m₀ m' ∧
      m' qI = BitVec.ofInt W (i : Int) ∧
      m' (addrRowPack i) = m qPack ∧
      m' (addrRowSum n i) = m qSum ∧
      (∀ a : Int, a ≠ addrRowPack i → a ≠ addrRowSum n i → (a ≤ -100 ∨ -19 ≤ a) → m' a = m a) := by
  have ho_eq : ∀ c : ℕ, BitVec.ofInt W (c : Int) = BitVec.ofNat W c := fun _ => rfl
  have ha1_toInt : (BitVec.ofInt W (addrRowPack i)).toInt = addrRowPack i := by
    apply toInt_ofInt_of_two_mul_le; unfold addrRowPack; omega
  have ha2_toInt : (BitVec.ofInt W (addrRowSum n i)).toInt = addrRowSum n i := by
    apply toInt_ofInt_of_two_mul_le; unfold addrRowSum; omega
  let s1 := qUpd m qTmp (BitVec.ofNat W 100)
  let s2 := qUpd s1 qTmp (BitVec.ofNat W (100 + i))
  let s3 := qUpd s2 qAddr (BitVec.ofInt W (addrRowPack i))
  let s4 := qUpd s3 (addrRowPack i) (m qPack)
  let s5 := qUpd s4 qTmp (BitVec.ofNat W (100 + i + n))
  let s6 := qUpd s5 qAddr (BitVec.ofInt W (addrRowSum n i))
  let s7 := qUpd s6 (addrRowSum n i) (m qSum)
  have hpres : ∀ a : Int, a ≠ addrRowPack i → a ≠ addrRowSum n i →
      (a ≤ -100 ∨ -19 ≤ a) → s7 a = m a := fun _ _ _ _ => by q_upd
  refine ⟨s7, ?_, hc.of_eq_on (fun a ha1 _ _ => hpres a (by q_omega) (by q_omega) (Or.inr (by omega))),
    (hpres qI (by q_omega) (by q_omega) (Or.inr (by q_omega))).trans hmI, ?_, ?_, hpres⟩
  · unfold quadRowStoreTail
    apply sl_const
    apply sl_add _ _ _ (BitVec.ofNat W (100 + i))
    · q_upd; rw [hmI, ho_eq, ← BitVec.ofNat_add]
    apply sl_sub _ _ _ (BitVec.ofInt W (addrRowPack i))
    · q_upd; rw [hc.z, ← ho_eq, ← bitvec_ofInt_sub]
      congr 1; unfold addrRowPack; push_cast; ring
    apply sl_store _ _ (addrRowPack i) (m qPack)
    · q_upd; exact ha1_toInt
    · q_upd
    apply sl_add _ _ _ (BitVec.ofNat W (100 + i + n))
    · q_upd; rw [hc.vN, ho_eq, ← BitVec.ofNat_add]
    apply sl_sub _ _ _ (BitVec.ofInt W (addrRowSum n i))
    · q_upd; rw [hc.z, ← ho_eq, ← bitvec_ofInt_sub]
      congr 1; unfold addrRowSum; push_cast; ring
    apply sl_store _ _ (addrRowSum n i) (m qSum)
    · q_upd; exact ha2_toInt
    · q_upd
    exact sl_nil s7
  · q_upd
  · q_upd

private lemma step_quadColInnerBody {W n κ : ℕ}
    {A B : Fin n → Fin n → Int}
    (hAddrW : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W)
    (m : Int → BitVec W)
    (hc : QuadConsts W n κ (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) m)
    {j k : ℕ} (hj : j < n) (hk : k < n)
    (hM_ge : (B ⟨n - 1 - k, by omega⟩ ⟨j, hj⟩).natAbs ≤ 2 ^ (κ * (Nat.log2 n + 1)))
    (hmJ : m qJ = BitVec.ofInt W (j : Int))
    (hmK : m qK = BitVec.ofInt W (k : Int))
    {packVal sumVal powVal : ℕ}
    (hmPack : m qPack = BitVec.ofNat W packVal)
    (hmSum : m qSum = BitVec.ofNat W sumVal)
    (hmPow : m qPow = BitVec.ofNat W powVal) :
    let M : ℕ := 2 ^ (κ * (Nat.log2 n + 1))
    let R : ℕ := 2 ^ ((2 * κ + 1) * (Nat.log2 n + 1) + 3)
    let y_rkj : ℕ := (B ⟨n - 1 - k, by omega⟩ ⟨j, hj⟩ + (M : Int)).toNat
    ∃ m' : Int → BitVec W,
      runStraightLine quadColInnerBody m = some m' ∧
      QuadConsts W n κ (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) m' ∧
      m' qPack = BitVec.ofNat W (packVal + y_rkj * powVal) ∧
      m' qSum = BitVec.ofNat W (sumVal + y_rkj) ∧
      m' qPow = BitVec.ofNat W (powVal * R) ∧
      (∀ a : Int, (a ≤ -100 ∨ -19 ≤ a) → m' a = m a) := by
  intro M R y_rkj
  have ho_eq : ∀ c : ℕ, BitVec.ofInt W (c : Int) = BitVec.ofNat W c := fun _ => rfl
  have ho1 : BitVec.ofInt W 1 = BitVec.ofNat W 1 := rfl
  let rk : ℕ := n - 1 - k
  have hrk_lt : rk < n := by dsimp [rk]; omega
  have hM_abs : (B ⟨rk, hrk_lt⟩ ⟨j, hj⟩).natAbs ≤ M := hM_ge
  have hkj_le : 1 + n * n + (rk * n + j) ≤ 2 * (n * n) := by
    have hlt : rk * n + j < n * n := by
      calc
        rk * n + j < rk * n + n := Nat.add_lt_add_left hj (rk * n)
        _ = (rk + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hrk_lt
    omega
  have haddr_toInt :
      (BitVec.ofNat W ((1 + n * n) + (rk * n + j))).toInt =
        ((1 + n * n + (rk * n + j) : ℕ) : Int) := by
    have hadd : (1 + n * n) + (rk * n + j) = 1 + n * n + (rk * n + j) := by omega
    rw [hadd, ← ho_eq]
    apply toInt_ofInt_of_two_mul_le
    rw [Int.natAbs_natCast]
    rw [sq] at hAddrW
    omega
  have hload_B : m (((1 + n * n + (rk * n + j) : ℕ) : Int)) =
      BitVec.ofInt W (B ⟨rk, hrk_lt⟩ ⟨j, hj⟩) := by
    rw [hc.inMem _ (Int.natCast_nonneg _) (Int.ofNat_le.mpr (by rw [Nat.mul_assoc]; omega))]
    exact loadWords_input_B A B ⟨rk, hrk_lt⟩ ⟨j, hj⟩
  have hy_cast : BitVec.ofInt W (B ⟨rk, hrk_lt⟩ ⟨j, hj⟩) + m qM = BitVec.ofNat W y_rkj := by
    rw [hc.vM]
    change BitVec.ofInt W (B ⟨rk, hrk_lt⟩ ⟨j, hj⟩) + BitVec.ofInt W (M : Int) = BitVec.ofNat W y_rkj
    rw [← BitVec.ofInt_add]
    have hnn : 0 ≤ B ⟨rk, hrk_lt⟩ ⟨j, hj⟩ + (M : Int) := by omega
    have htoNat : ((y_rkj : ℕ) : Int) = B ⟨rk, hrk_lt⟩ ⟨j, hj⟩ + (M : Int) :=
      Int.toNat_of_nonneg hnn
    rw [← htoNat]; rfl
  let s1 := qUpd m qTmp (BitVec.ofNat W (n - 1))
  let s2 := qUpd s1 qTmp (BitVec.ofNat W rk)
  let s3 := qUpd s2 qAddr (BitVec.ofNat W (rk * n))
  let s4 := qUpd s3 qAddr (BitVec.ofNat W (rk * n + j))
  let s5 := qUpd s4 qAddr (BitVec.ofNat W ((1 + n * n) + (rk * n + j)))
  let s6 := qUpd s5 qVal (BitVec.ofInt W (B ⟨rk, hrk_lt⟩ ⟨j, hj⟩))
  let s7 := qUpd s6 qVal (BitVec.ofNat W y_rkj)
  let s8 := qUpd s7 qSum (BitVec.ofNat W (sumVal + y_rkj))
  let s9 := qUpd s8 qTmp (BitVec.ofNat W (y_rkj * powVal))
  let s10 := qUpd s9 qPack (BitVec.ofNat W (packVal + y_rkj * powVal))
  let s11 := qUpd s10 qPow (BitVec.ofNat W (powVal * R))
  have hpres : ∀ a : Int, (a ≤ -100 ∨ -19 ≤ a) → s11 a = m a := fun _ _ => by q_upd
  refine ⟨s11, ?_, hc.of_eq_on (fun a ha1 _ _ => hpres a (Or.inr (by omega))), ?_, ?_, ?_, hpres⟩
  · unfold quadColInnerBody
    apply sl_sub _ _ _ (BitVec.ofNat W (n - 1))
    · rw [hc.vN, hc.one, ho_eq, ho1, bitvec_ofNat_sub_one (by omega)]
    apply sl_sub _ _ _ (BitVec.ofNat W rk)
    · q_upd; rw [hmK, ho_eq]
      exact sub_eq_iff_eq_add.mpr (by rw [← BitVec.ofNat_add]; congr 1; omega)
    apply sl_mul _ _ _ (BitVec.ofNat W (rk * n))
    · q_upd; rw [hc.vN, ho_eq, ← BitVec.ofNat_mul]
    apply sl_add _ _ _ (BitVec.ofNat W (rk * n + j))
    · q_upd; rw [hmJ, ho_eq, ← BitVec.ofNat_add]
    apply sl_add _ _ _ (BitVec.ofNat W ((1 + n * n) + (rk * n + j)))
    · q_upd; rw [hc.vBB, ho_eq, ← BitVec.ofNat_add]
    apply sl_load _ _ (((1 + n * n + (rk * n + j) : ℕ) : Int)) (BitVec.ofInt W (B ⟨rk, hrk_lt⟩ ⟨j, hj⟩))
    · q_upd; exact haddr_toInt
    · q_upd; exact hload_B
    apply sl_add _ _ _ (BitVec.ofNat W y_rkj)
    · q_upd; exact hy_cast
    apply sl_add _ _ _ (BitVec.ofNat W (sumVal + y_rkj))
    · q_upd; rw [hmSum, ← BitVec.ofNat_add]
    apply sl_mul _ _ _ (BitVec.ofNat W (y_rkj * powVal))
    · q_upd; rw [hmPow, ← BitVec.ofNat_mul]
    apply sl_add _ _ _ (BitVec.ofNat W (packVal + y_rkj * powVal))
    · q_upd; rw [hmPack, ← BitVec.ofNat_add]
    apply sl_mul _ _ _ (BitVec.ofNat W (powVal * R))
    · q_upd; rw [hmPow, hc.vRadix, ← BitVec.ofNat_mul]
    exact sl_nil s11
  · q_upd
  · q_upd
  · q_upd

private lemma step_quadColStoreTail {W n κ : ℕ} {m₀ : Int → BitVec W}
    (hScratchW : 2 * (100 + 4 * n + 1) ≤ 2 ^ W)
    (m : Int → BitVec W) (hc : QuadConsts W n κ m₀ m)
    {j : ℕ} (hj : j < n) (hmJ : m qJ = BitVec.ofInt W (j : Int)) :
    ∃ m' : Int → BitVec W,
      runStraightLine quadColStoreTail m = some m' ∧
      QuadConsts W n κ m₀ m' ∧
      m' qJ = BitVec.ofInt W (j : Int) ∧
      m' (addrColPack n j) = m qPack ∧
      m' (addrColSum n j) = m qSum ∧
      (∀ a : Int, a ≠ addrColPack n j → a ≠ addrColSum n j → (a ≤ -100 ∨ -19 ≤ a) → m' a = m a) := by
  have ho_eq : ∀ c : ℕ, BitVec.ofInt W (c : Int) = BitVec.ofNat W c := fun _ => rfl
  have ha1_toInt : (BitVec.ofInt W (addrColPack n j)).toInt = addrColPack n j := by
    apply toInt_ofInt_of_two_mul_le; unfold addrColPack; omega
  have ha2_toInt : (BitVec.ofInt W (addrColSum n j)).toInt = addrColSum n j := by
    apply toInt_ofInt_of_two_mul_le; unfold addrColSum; omega
  let s1 := qUpd m qTmp (BitVec.ofNat W 100)
  let s2 := qUpd s1 qTmp (BitVec.ofNat W (100 + n))
  let s3 := qUpd s2 qTmp (BitVec.ofNat W (100 + n + n))
  let s4 := qUpd s3 qTmp (BitVec.ofNat W (100 + n + n + j))
  let s5 := qUpd s4 qAddr (BitVec.ofInt W (addrColPack n j))
  let s6 := qUpd s5 (addrColPack n j) (m qPack)
  let s7 := qUpd s6 qTmp (BitVec.ofNat W (100 + n + n + j + n))
  let s8 := qUpd s7 qAddr (BitVec.ofInt W (addrColSum n j))
  let s9 := qUpd s8 (addrColSum n j) (m qSum)
  have hpres : ∀ a : Int, a ≠ addrColPack n j → a ≠ addrColSum n j →
      (a ≤ -100 ∨ -19 ≤ a) → s9 a = m a := fun _ _ _ _ => by q_upd
  refine ⟨s9, ?_, hc.of_eq_on (fun a ha1 _ _ => hpres a (by q_omega) (by q_omega) (Or.inr (by omega))),
    (hpres qJ (by q_omega) (by q_omega) (Or.inr (by q_omega))).trans hmJ, ?_, ?_, hpres⟩
  · unfold quadColStoreTail
    apply sl_const
    apply sl_add _ _ _ (BitVec.ofNat W (100 + n))
    · q_upd; rw [hc.vN, ho_eq, ← BitVec.ofNat_add]
    apply sl_add _ _ _ (BitVec.ofNat W (100 + n + n))
    · q_upd; rw [hc.vN, ho_eq, ← BitVec.ofNat_add]
    apply sl_add _ _ _ (BitVec.ofNat W (100 + n + n + j))
    · q_upd; rw [hmJ, ho_eq, ← BitVec.ofNat_add]
    apply sl_sub _ _ _ (BitVec.ofInt W (addrColPack n j))
    · q_upd; rw [hc.z, ← ho_eq, ← bitvec_ofInt_sub]
      congr 1; unfold addrColPack; push_cast; ring
    apply sl_store _ _ (addrColPack n j) (m qPack)
    · q_upd; exact ha1_toInt
    · q_upd
    apply sl_add _ _ _ (BitVec.ofNat W (100 + n + n + j + n))
    · q_upd; rw [hc.vN, ho_eq, ← BitVec.ofNat_add]
    apply sl_sub _ _ _ (BitVec.ofInt W (addrColSum n j))
    · q_upd; rw [hc.z, ← ho_eq, ← bitvec_ofInt_sub]
      congr 1; unfold addrColSum; push_cast; ring
    apply sl_store _ _ (addrColSum n j) (m qSum)
    · q_upd; exact ha2_toInt
    · q_upd
    exact sl_nil s9
  · q_upd
  · q_upd

private lemma step_quadExtractBody {W n κ : ℕ}
    {A B : Fin n → Fin n → Int}
    (hn_pos : 0 < n)
    (hAddrW : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W)
    (hScratchW : 2 * (100 + 4 * n + 1) ≤ 2 ^ W)
    (hKronW : (2 * n - 1) * ((2 * κ + 1) * (Nat.log2 n + 1) + 3) ≤ W)
    (hShift_lt : (n - 1) * ((2 * κ + 1) * (Nat.log2 n + 1) + 3) < 2 ^ W)
    (hS_bound : n * (2 * 2 ^ (κ * (Nat.log2 n + 1))) ^ 2 <
      2 ^ ((2 * κ + 1) * (Nat.log2 n + 1) + 3))
    (hA : ∀ p q, (A p q).natAbs ≤ 2 ^ (κ * (Nat.log2 n + 1)))
    (hB : ∀ p q, (B p q).natAbs ≤ 2 ^ (κ * (Nat.log2 n + 1)))
    (m₀ m : Int → BitVec W) (hc : QuadConsts W n κ m₀ m)
    {i j : ℕ} (hi : i < n) (hj : j < n)
    (hmI : m qI = BitVec.ofInt W (i : Int))
    (hmJ : m qJ = BitVec.ofInt W (j : Int))
    (hRowP : m (addrRowPack i) = BitVec.ofNat W
      (∑ u : Fin n, (A ⟨i, hi⟩ u + ((2 ^ (κ * (Nat.log2 n + 1)) : ℕ) : Int)).toNat *
        (2 ^ ((2 * κ + 1) * (Nat.log2 n + 1) + 3)) ^ u.1))
    (hRowS : m (addrRowSum n i) = BitVec.ofNat W
      (∑ u : Fin n, (A ⟨i, hi⟩ u + ((2 ^ (κ * (Nat.log2 n + 1)) : ℕ) : Int)).toNat))
    (hColP : m (addrColPack n j) = BitVec.ofNat W
      (∑ u : Fin n, (B ⟨n - 1 - u.1, by omega⟩ ⟨j, hj⟩ +
          ((2 ^ (κ * (Nat.log2 n + 1)) : ℕ) : Int)).toNat *
        (2 ^ ((2 * κ + 1) * (Nat.log2 n + 1) + 3)) ^ u.1))
    (hColS : m (addrColSum n j) = BitVec.ofNat W
      (∑ u : Fin n, (B ⟨n - 1 - u.1, by omega⟩ ⟨j, hj⟩ +
          ((2 ^ (κ * (Nat.log2 n + 1)) : ℕ) : Int)).toNat)) :
    let outCell : Int := ((1 + 2 * n * n + (i * n + j) : ℕ) : Int)
    ∃ m' : Int → BitVec W,
      runStraightLine quadExtractBody m = some m' ∧
      QuadConsts W n κ m₀ m' ∧
      m' outCell = BitVec.ofInt W (∑ k : Fin n, A ⟨i, hi⟩ k * B k ⟨j, hj⟩) ∧
      (∀ a : Int, a ≠ outCell → (a ≤ -100 ∨ -19 ≤ a) → m' a = m a) := by
  intro outCell
  let L : ℕ := Nat.log2 n + 1
  let M : ℕ := 2 ^ (κ * L)
  let S : ℕ := (2 * κ + 1) * L + 3
  let R : ℕ := 2 ^ S
  have hKron_S : (2 * n - 1) * S ≤ W := hKronW
  have hShift_S : (n - 1) * S < 2 ^ W := hShift_lt
  have hS_bound' : n * (2 * M) ^ 2 < 2 ^ S := hS_bound
  have hA_M : ∀ p q, (A p q).natAbs ≤ M := hA
  have hB_M : ∀ p q, (B p q).natAbs ≤ M := hB
  let X_row : Fin 1 → Fin n → ℕ := fun _ k => (A ⟨i, hi⟩ k + (M : Int)).toNat
  let Y_col : Fin n → Fin 1 → ℕ := fun k _ => (B k ⟨j, hj⟩ + (M : Int)).toNat
  have ho_eq : ∀ c : ℕ, BitVec.ofInt W (c : Int) = BitVec.ofNat W c := fun _ => rfl
  have hPackL_eq : (∑ u : Fin n, (A ⟨i, hi⟩ u + (M : Int)).toNat * R ^ u.1) =
      compactPackLeft R X_row := by
    unfold compactPackLeft compactLeftSlot
    rw [Fin.sum_univ_one]
    simp [X_row]
  let revEquiv : Fin n ≃ Fin n :=
    { toFun := fun u => ⟨n - 1 - u.1, by omega⟩
      invFun := fun u => ⟨n - 1 - u.1, by omega⟩
      left_inv := fun u => Fin.ext (by dsimp; omega)
      right_inv := fun u => Fin.ext (by dsimp; omega) }
  have hPackR_eq :
      (∑ u : Fin n, (B ⟨n - 1 - u.1, by omega⟩ ⟨j, hj⟩ + (M : Int)).toNat * R ^ u.1) =
      compactPackRight R 1 Y_col := by
    unfold compactPackRight compactRightSlot
    simp_rw [Fin.sum_univ_one, Fin.val_zero, zero_mul, zero_add]
    rw [← Equiv.sum_comp revEquiv (fun k : Fin n => Y_col k 0 * R ^ (n - 1 - k.1))]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hrev : revEquiv u = ⟨n - 1 - u.1, by omega⟩ := rfl
    rw [hrev]
    dsimp only [Y_col]
    rw [show n - 1 - (n - 1 - u.1) = u.1 by omega]
  have hColSum_eq :
      (∑ u : Fin n, (B ⟨n - 1 - u.1, by omega⟩ ⟨j, hj⟩ + (M : Int)).toNat) =
      ∑ k : Fin n, Y_col k 0 :=
    Equiv.sum_comp revEquiv (fun k : Fin n => Y_col k 0)
  have hX_le : ∀ p k, X_row p k ≤ 2 * M := fun _ k => by
    dsimp [X_row]
    have := hA_M ⟨i, hi⟩ k; omega
  have hY_le : ∀ k q, Y_col k q ≤ 2 * M := fun k _ => by
    dsimp [Y_col]
    have := hB_M k ⟨j, hj⟩; omega
  have hW_1D : (1 * n * 1 + n - 1) * S ≤ W := by
    have : 1 * n * 1 + n - 1 = 2 * n - 1 := by omega
    rwa [this]
  have hshift_toNat : (BitVec.ofNat W ((n - 1) * S)).toNat =
      compactTargetSlot 1 n (0 : Fin 1) (0 : Fin 1) * S := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hShift_S]
    unfold compactTargetSlot; simp
  have hextract_bv :
      (((BitVec.ofNat W (compactPackLeft R X_row) *
            BitVec.ofNat W (compactPackRight R 1 Y_col)) >>>
          (BitVec.ofNat W ((n - 1) * S)).toNat) &&&
        BitVec.ofNat W (R - 1)) =
      BitVec.ofNat W (∑ k : Fin n, X_row 0 k * Y_col k 0) := by
    apply BitVec.eq_of_toNat_eq
    rw [hshift_toNat]
    have htoNat := compactKronecker3D_bitvec_extracts_matmul hn_pos hS_bound' hW_1D hX_le hY_le 0 0
    change (((BitVec.ofNat W (compactPackLeft R X_row) *
          BitVec.ofNat W (compactPackRight R 1 Y_col)) >>>
        (compactTargetSlot 1 n (0 : Fin 1) (0 : Fin 1) * S)) &&&
      BitVec.ofNat W (R - 1)).toNat = _ at htoNat
    rw [htoNat, BitVec.toNat_ofNat]
    have hsum_lt : (∑ k : Fin n, X_row 0 k * Y_col k 0) < 2 ^ W := by
      have hle : (∑ k : Fin n, X_row 0 k * Y_col k 0) ≤ n * (2 * M) ^ 2 := by
        calc
          (∑ k : Fin n, X_row 0 k * Y_col k 0) ≤ ∑ _k : Fin n, (2 * M) ^ 2 :=
            Finset.sum_le_sum fun k _ => by rw [sq]; exact Nat.mul_le_mul (hX_le 0 k) (hY_le k 0)
          _ = n * (2 * M) ^ 2 := by simp
      have hSW : S ≤ W :=
        le_trans (by simpa using Nat.mul_le_mul_right S (show 1 ≤ 2 * n - 1 by omega)) hKron_S
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hS_bound' (Nat.pow_le_pow_right (by omega) hSW))
    exact (Nat.mod_eq_of_lt hsum_lt).symm
  let sumA_nat : ℕ := ∑ k : Fin n, X_row 0 k
  let sumB_nat : ℕ := ∑ k : Fin n, Y_col k 0
  let dot_nat : ℕ := ∑ k : Fin n, X_row 0 k * Y_col k 0
  have hunshift_int :
      ((dot_nat : ℕ) : Int) - (M : Int) * (sumA_nat : Int) -
          (M : Int) * (sumB_nat : Int) + ((n * M ^ 2 : ℕ) : Int) =
        ∑ k : Fin n, A ⟨i, hi⟩ k * B k ⟨j, hj⟩ := by
    have hX_int : ∀ k : Fin n, ((X_row 0 k : ℕ) : Int) = A ⟨i, hi⟩ k + (M : Int) := fun k => by
      dsimp [X_row]; apply Int.toNat_of_nonneg
      have := hA_M ⟨i, hi⟩ k; omega
    have hY_int : ∀ k : Fin n, ((Y_col k 0 : ℕ) : Int) = B k ⟨j, hj⟩ + (M : Int) := fun k => by
      dsimp [Y_col]; apply Int.toNat_of_nonneg
      have := hB_M k ⟨j, hj⟩; omega
    have hdot_cast : ((dot_nat : ℕ) : Int) =
        ∑ k : Fin n, (A ⟨i, hi⟩ k + (M : Int)) * (B k ⟨j, hj⟩ + (M : Int)) := by
      dsimp [dot_nat]; push_cast
      exact Finset.sum_congr rfl fun k _ => by rw [hX_int k, hY_int k]
    have hsumA_cast : (M : Int) * (sumA_nat : Int) =
        ∑ k : Fin n, (M : Int) * (A ⟨i, hi⟩ k + (M : Int)) := by
      dsimp [sumA_nat]; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hX_int k]
    have hsumB_cast : (M : Int) * (sumB_nat : Int) =
        ∑ k : Fin n, (M : Int) * (B k ⟨j, hj⟩ + (M : Int)) := by
      dsimp [sumB_nat]; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hY_int k]
    have hnm2_cast : ((n * M ^ 2 : ℕ) : Int) = ∑ _k : Fin n, (M : Int) ^ 2 := by
      simp
    rw [hdot_cast, hsumA_cast, hsumB_cast, hnm2_cast,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have haRP : (BitVec.ofInt W (addrRowPack i)).toInt = addrRowPack i := by
    apply toInt_ofInt_of_two_mul_le; unfold addrRowPack; omega
  have haRS : (BitVec.ofInt W (addrRowSum n i)).toInt = addrRowSum n i := by
    apply toInt_ofInt_of_two_mul_le; unfold addrRowSum; omega
  have haCP : (BitVec.ofInt W (addrColPack n j)).toInt = addrColPack n j := by
    apply toInt_ofInt_of_two_mul_le; unfold addrColPack; omega
  have haCS : (BitVec.ofInt W (addrColSum n j)).toInt = addrColSum n j := by
    apply toInt_ofInt_of_two_mul_le; unfold addrColSum; omega
  have haOut : (BitVec.ofNat W ((1 + 2 * n * n) + (i * n + j))).toInt = outCell := by
    have hadd : (1 + 2 * n * n) + (i * n + j) = 1 + 2 * (n * n) + (i * n + j) := by ring
    have hout_eq : outCell = ((1 + 2 * (n * n) + (i * n + j) : ℕ) : Int) := by
      dsimp [outCell]; congr 1; ring
    rw [hadd, hout_eq, ← ho_eq]
    apply toInt_ofInt_of_two_mul_le
    have hij_lt : i * n + j < n * n := by
      calc
        i * n + j < i * n + n := Nat.add_lt_add_left hj (i * n)
        _ = (i + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Int.natAbs_natCast]
    rw [sq] at hAddrW
    omega
  let extPart1 : List StdInstr :=
    [.const qTmp 100,
     .add qTmp qTmp qI,
     .sub qAddr qZero qTmp,
     .load qPack qAddr,
     .add qTmp qTmp qN,
     .sub qAddr qZero qTmp,
     .load qSum qAddr,
     .const qTmp 100,
     .add qTmp qTmp qN,
     .add qTmp qTmp qN,
     .add qTmp qTmp qJ,
     .sub qAddr qZero qTmp,
     .load qPow qAddr,
     .mul qVal qPack qPow,
     .shr qVal qVal qShift,
     .bitAnd qVal qVal qMask]
  let extPart2 : List StdInstr :=
    [.mul qTmp qM qSum,
     .sub qVal qVal qTmp,
     .const qTmp 100,
     .add qTmp qTmp qN,
     .add qTmp qTmp qN,
     .add qTmp qTmp qN,
     .add qTmp qTmp qJ,
     .sub qAddr qZero qTmp,
     .load qSum qAddr,
     .mul qTmp qM qSum,
     .sub qVal qVal qTmp,
     .add qVal qVal qNM2,
     .mul qAddr qI qN,
     .add qAddr qAddr qJ,
     .add qAddr qBaseOut qAddr,
     .store qAddr qVal]
  have hext_split : quadExtractBody = extPart1 ++ extPart2 := rfl
  obtain ⟨m₁, hrun₁, hm₁_val, hm₁_sum, hpres₁⟩ :
      ∃ m₁ : Int → BitVec W,
        runStraightLine extPart1 m = some m₁ ∧
        m₁ qVal = BitVec.ofInt W ((dot_nat : ℕ) : Int) ∧
        m₁ qSum = BitVec.ofInt W ((sumA_nat : ℕ) : Int) ∧
        (∀ a : Int, (a ≤ -100 ∨ -19 ≤ a) → m₁ a = m a) := by
    let pL := BitVec.ofNat W (compactPackLeft R X_row)
    let pR := BitVec.ofNat W (compactPackRight R 1 Y_col)
    let s1 := qUpd m qTmp (BitVec.ofNat W 100)
    let s2 := qUpd s1 qTmp (BitVec.ofNat W (100 + i))
    let s3 := qUpd s2 qAddr (BitVec.ofInt W (addrRowPack i))
    let s4 := qUpd s3 qPack pL
    let s5 := qUpd s4 qTmp (BitVec.ofNat W (100 + i + n))
    let s6 := qUpd s5 qAddr (BitVec.ofInt W (addrRowSum n i))
    let s7 := qUpd s6 qSum (BitVec.ofNat W sumA_nat)
    let s8 := qUpd s7 qTmp (BitVec.ofNat W 100)
    let s9 := qUpd s8 qTmp (BitVec.ofNat W (100 + n))
    let s10 := qUpd s9 qTmp (BitVec.ofNat W (100 + n + n))
    let s11 := qUpd s10 qTmp (BitVec.ofNat W (100 + n + n + j))
    let s12 := qUpd s11 qAddr (BitVec.ofInt W (addrColPack n j))
    let s13 := qUpd s12 qPow pR
    let s14 := qUpd s13 qVal (pL * pR)
    let s15 := qUpd s14 qVal ((pL * pR) >>> (BitVec.ofNat W ((n - 1) * S)).toNat)
    let s16 := qUpd s15 qVal (BitVec.ofNat W dot_nat)
    have hp : ∀ a : Int, (a ≤ -100 ∨ -19 ≤ a) → s16 a = m a := fun _ _ => by q_upd
    refine ⟨s16, ?_, rfl, ?_, hp⟩
    · dsimp only [extPart1]
      apply sl_const
      apply sl_add _ _ _ (BitVec.ofNat W (100 + i))
      · q_upd; rw [hmI, ho_eq, ← BitVec.ofNat_add]
      apply sl_sub _ _ _ (BitVec.ofInt W (addrRowPack i))
      · q_upd; rw [hc.z, ← ho_eq, ← bitvec_ofInt_sub]
        congr 1; unfold addrRowPack; push_cast; ring
      apply sl_load _ _ (addrRowPack i) pL
      · q_upd; exact haRP
      · q_upd; exact hRowP.trans (congrArg (BitVec.ofNat W) hPackL_eq)
      apply sl_add _ _ _ (BitVec.ofNat W (100 + i + n))
      · q_upd; rw [hc.vN, ho_eq, ← BitVec.ofNat_add]
      apply sl_sub _ _ _ (BitVec.ofInt W (addrRowSum n i))
      · q_upd; rw [hc.z, ← ho_eq, ← bitvec_ofInt_sub]
        congr 1; unfold addrRowSum; push_cast; ring
      apply sl_load _ _ (addrRowSum n i) (BitVec.ofNat W sumA_nat)
      · q_upd; exact haRS
      · q_upd; exact hRowS
      apply sl_const
      apply sl_add _ _ _ (BitVec.ofNat W (100 + n))
      · q_upd; rw [hc.vN, ho_eq, ← BitVec.ofNat_add]
      apply sl_add _ _ _ (BitVec.ofNat W (100 + n + n))
      · q_upd; rw [hc.vN, ho_eq, ← BitVec.ofNat_add]
      apply sl_add _ _ _ (BitVec.ofNat W (100 + n + n + j))
      · q_upd; rw [hmJ, ho_eq, ← BitVec.ofNat_add]
      apply sl_sub _ _ _ (BitVec.ofInt W (addrColPack n j))
      · q_upd; rw [hc.z, ← ho_eq, ← bitvec_ofInt_sub]
        congr 1; unfold addrColPack; push_cast; ring
      apply sl_load _ _ (addrColPack n j) pR
      · q_upd; exact haCP
      · q_upd; exact hColP.trans (congrArg (BitVec.ofNat W) hPackR_eq)
      apply sl_mul _ _ _ (pL * pR)
      · q_upd
      apply sl_shr _ _ _ ((pL * pR) >>> (BitVec.ofNat W ((n - 1) * S)).toNat)
      · q_upd; rw [hc.vShift]
      apply sl_bitAnd _ _ _ (BitVec.ofNat W dot_nat)
      · q_upd; rw [hc.vMask]; exact hextract_bv
      exact sl_nil s16
    · q_upd
  have hc₁ : QuadConsts W n κ m₀ m₁ := hc.of_eq_on fun a ha1 _ _ => hpres₁ a (Or.inr (by omega))
  have hm₁_I : m₁ qI = BitVec.ofInt W (i : Int) := (hpres₁ qI (Or.inr (by q_omega))).trans hmI
  have hm₁_J : m₁ qJ = BitVec.ofInt W (j : Int) := (hpres₁ qJ (Or.inr (by q_omega))).trans hmJ
  have hm₁_CS : m₁ (addrColSum n j) = BitVec.ofInt W ((sumB_nat : ℕ) : Int) := by
    rw [hpres₁ (addrColSum n j) (Or.inl (by q_omega)), hColS, hColSum_eq]; rfl
  let v1 : Int := ((dot_nat : ℕ) : Int) - (M : Int) * (sumA_nat : Int)
  let v2 : Int := v1 - (M : Int) * (sumB_nat : Int)
  let v3 : Int := ∑ k : Fin n, A ⟨i, hi⟩ k * B k ⟨j, hj⟩
  let u1 := qUpd m₁ qTmp (BitVec.ofInt W ((M : Int) * (sumA_nat : Int)))
  let u2 := qUpd u1 qVal (BitVec.ofInt W v1)
  let u3 := qUpd u2 qTmp (BitVec.ofNat W 100)
  let u4 := qUpd u3 qTmp (BitVec.ofNat W (100 + n))
  let u5 := qUpd u4 qTmp (BitVec.ofNat W (100 + n + n))
  let u6 := qUpd u5 qTmp (BitVec.ofNat W (100 + n + n + n))
  let u7 := qUpd u6 qTmp (BitVec.ofNat W (100 + n + n + n + j))
  let u8 := qUpd u7 qAddr (BitVec.ofInt W (addrColSum n j))
  let u9 := qUpd u8 qSum (BitVec.ofInt W ((sumB_nat : ℕ) : Int))
  let u10 := qUpd u9 qTmp (BitVec.ofInt W ((M : Int) * (sumB_nat : Int)))
  let u11 := qUpd u10 qVal (BitVec.ofInt W v2)
  let u12 := qUpd u11 qVal (BitVec.ofInt W v3)
  let u13 := qUpd u12 qAddr (BitVec.ofNat W (i * n))
  let u14 := qUpd u13 qAddr (BitVec.ofNat W (i * n + j))
  let u15 := qUpd u14 qAddr (BitVec.ofNat W ((1 + 2 * n * n) + (i * n + j)))
  let u16 := qUpd u15 outCell (BitVec.ofInt W v3)
  have hM_mul_A : m₁ qM * m₁ qSum = BitVec.ofInt W ((M : Int) * (sumA_nat : Int)) := by
    rw [hc₁.vM, hm₁_sum]
    change BitVec.ofInt W (M : Int) * BitVec.ofInt W (sumA_nat : Int) = _
    rw [← BitVec.ofInt_mul]
  have hM_mul_B : m₁ qM * BitVec.ofInt W ((sumB_nat : ℕ) : Int) =
      BitVec.ofInt W ((M : Int) * (sumB_nat : Int)) := by
    rw [hc₁.vM]
    change BitVec.ofInt W (M : Int) * BitVec.ofInt W (sumB_nat : Int) = _
    rw [← BitVec.ofInt_mul]
  have hNM2_add : BitVec.ofInt W v2 + m₁ qNM2 = BitVec.ofInt W v3 := by
    rw [hc₁.vNM2]
    change BitVec.ofInt W v2 + BitVec.ofInt W ((n * M ^ 2 : ℕ) : Int) = BitVec.ofInt W v3
    rw [← BitVec.ofInt_add]
    exact congrArg (BitVec.ofInt W) hunshift_int
  have hrun₂ : runStraightLine extPart2 m₁ = some u16 := by
    dsimp only [extPart2]
    apply sl_mul _ _ _ (BitVec.ofInt W ((M : Int) * (sumA_nat : Int)))
    · exact hM_mul_A
    apply sl_sub _ _ _ (BitVec.ofInt W v1)
    · q_upd; rw [hm₁_val, ← bitvec_ofInt_sub]
    apply sl_const
    apply sl_add _ _ _ (BitVec.ofNat W (100 + n))
    · q_upd; rw [hc₁.vN, ho_eq, ← BitVec.ofNat_add]
    apply sl_add _ _ _ (BitVec.ofNat W (100 + n + n))
    · q_upd; rw [hc₁.vN, ho_eq, ← BitVec.ofNat_add]
    apply sl_add _ _ _ (BitVec.ofNat W (100 + n + n + n))
    · q_upd; rw [hc₁.vN, ho_eq, ← BitVec.ofNat_add]
    apply sl_add _ _ _ (BitVec.ofNat W (100 + n + n + n + j))
    · q_upd; rw [hm₁_J, ho_eq, ← BitVec.ofNat_add]
    apply sl_sub _ _ _ (BitVec.ofInt W (addrColSum n j))
    · q_upd; rw [hc₁.z, ← ho_eq, ← bitvec_ofInt_sub]
      congr 1; unfold addrColSum; push_cast; ring
    apply sl_load _ _ (addrColSum n j) (BitVec.ofInt W ((sumB_nat : ℕ) : Int))
    · q_upd; exact haCS
    · q_upd; exact hm₁_CS
    apply sl_mul _ _ _ (BitVec.ofInt W ((M : Int) * (sumB_nat : Int)))
    · q_upd; exact hM_mul_B
    apply sl_sub _ _ _ (BitVec.ofInt W v2)
    · q_upd; rw [← bitvec_ofInt_sub]
    apply sl_add _ _ _ (BitVec.ofInt W v3)
    · q_upd; exact hNM2_add
    apply sl_mul _ _ _ (BitVec.ofNat W (i * n))
    · q_upd; rw [hm₁_I, hc₁.vN, ho_eq, ho_eq, ← BitVec.ofNat_mul]
    apply sl_add _ _ _ (BitVec.ofNat W (i * n + j))
    · q_upd; rw [hm₁_J, ho_eq, ← BitVec.ofNat_add]
    apply sl_add _ _ _ (BitVec.ofNat W ((1 + 2 * n * n) + (i * n + j)))
    · q_upd; rw [hc₁.vBO, ho_eq, ← BitVec.ofNat_add]
    apply sl_store _ _ outCell (BitVec.ofInt W v3)
    · q_upd; exact haOut
    · q_upd
    exact sl_nil u16
  have hpres₂ : ∀ a : Int, a ≠ outCell → (a ≤ -100 ∨ -19 ≤ a) → u16 a = m a := fun a hne ha => by
    have hu15 : u16 a = m₁ a := by
      have hne' : a ≠ ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) := hne
      q_upd
    exact hu15.trans (hpres₁ a ha)
  refine ⟨u16, ?_,
    hc.of_eq_on (fun a ha1 _ ha2 => hpres₂ a
      (by
        dsimp [outCell]
        have hlt : a < ((1 + 2 * n * n + (i * n + j) : ℕ) : Int) :=
          lt_of_le_of_lt ha2 (Int.ofNat_lt.mpr (by omega))
        exact ne_of_lt hlt)
      (Or.inr (by omega))),
    qUpd_same _ _ _, hpres₂⟩
  rw [hext_split, runStraightLine_append, hrun₁, Option.bind_some, hrun₂]

local macro "q_upd0" : tactic =>
  `(tactic| ((try simp (discharger := q_omega) only [qUpd_same, qUpd_ne]); try rfl))

set_option maxHeartbeats 400000 in
/-- **Correctness of the Fixed Uniform `O(n²)` Linear-Word Solver (`uniformQuadraticMatMulProg κ`)**:
For every polynomial input bound `κ : ℕ`, every dimension `n : ℕ`, every linear word length
`W ≥ (4 * κ + 12) * n * (Nat.log2 n + 1)`, and all signed `[-n^κ, n^κ]`-bounded `n × n` integer
matrices `A, B`, `uniformQuadraticMatMulProg κ` solves `IntMatMulProblem` in
`uniformQuadraticTime n = 100 * n ^ 2 + 100` steps. -/
theorem uniformQuadraticMatMulProg_solves_signed {κ n W : ℕ}
    (hW : (4 * κ + 12) * n * (Nat.log2 n + 1) ≤ W)
    (A B : Fin n → Fin n → Int)
    (hA_raw : ∀ i k, (A i k).natAbs ≤ n ^ κ)
    (hB_raw : ∀ k j, (B k j).natAbs ≤ n ^ κ) :
    IntMatMulProblem.SolvedByStd (n := n) (A, B) (uniformQuadraticMatMulProg κ) W
      (uniformQuadraticTime n) := by
  let P := uniformQuadraticMatMulProg κ
  let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))
  have hm₀_0 : m₀ 0 = BitVec.ofInt W (n : Int) := by simp [m₀, loadWords]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · -- `n = 0`: `quadLogPrefix` reaches `.accept` at `pc = 5` in `6` steps (`≤ 100`).
    have hget0 : P.getD 0 .reject = .const qZero 0 := rfl
    have hget1 : P.getD 1 .reject = .const qOne 1 := rfl
    have hget2 : P.getD 2 .reject = .load qN qZero := rfl
    have hget3 : P.getD 3 .reject = .sub qCond qZero qN := rfl
    have hget4 : P.getD 4 .reject = .bltz qCond 6 := rfl
    have hget5 : P.getD 5 .reject = .accept := rfl
    let s1 : Int → BitVec W := fun x => if x = qZero then BitVec.ofNat W 0 else m₀ x
    let s2 : Int → BitVec W := fun x => if x = qOne then BitVec.ofNat W 1 else s1 x
    let s3 : Int → BitVec W := fun x => if x = qN then s2 (s2 qZero).toInt else s2 x
    let s4 : Int → BitVec W := fun x => if x = qCond then s3 qZero - s3 qN else s3 x
    have hs4_not_neg : ¬ ((s4 qCond).toInt < 0) := by
      have hs2_z : s2 qZero = 0#W := by
        dsimp [s2, s1]; simp only [show qZero ≠ qOne by decide, ↓reduceIte]
      have hz0 : (0#W).toInt = 0 := BitVec.toInt_zero
      have hs3_z : s3 qZero = 0#W := by
        dsimp [s3]; simp only [show qZero ≠ qN by decide, ↓reduceIte, hs2_z]
      have hs3_N : s3 qN = 0#W := by
        change s2 (s2 qZero).toInt = 0#W
        rw [hs2_z, hz0]
        dsimp [s2, s1]
        simp only [show (0 : Int) ≠ qOne by decide, show (0 : Int) ≠ qZero by decide,
          ↓reduceIte, hm₀_0]
        rfl
      have hs4_c : s4 qCond = 0#W := by
        change s3 qZero - s3 qN = 0#W
        rw [hs3_z, hs3_N, BitVec.sub_self]
      rw [hs4_c, hz0]; omega
    have hex6 : execStd P 6 0 m₀ = some (true, s4) := by
      rw [execStd, hget0]
      change execStd P 5 1 s1 = _
      rw [execStd, hget1]
      change execStd P 4 2 s2 = _
      rw [execStd, hget2]
      change execStd P 3 3 s3 = _
      rw [execStd, hget3]
      change execStd P 2 4 s4 = _
      rw [execStd, hget4]
      dsimp only
      simp only [eq_false hs4_not_neg, ↓reduceIte]
      rw [execStd, hget5]
    exact ⟨true, s4, execStd_mono P (by unfold uniformQuadraticTime; omega) 0 m₀ hex6,
      ⟨fun _ => trivial, fun _ => rfl⟩, fun i => i.elim0⟩
  · -- `n ≥ 1`: establish all word-length bounds from `W ≥ (4 * κ + 12) * n * L`.
    let L : ℕ := Nat.log2 n + 1
    let M : ℕ := 2 ^ (κ * L)
    let S : ℕ := (2 * κ + 1) * L + 3
    let R : ℕ := 2 ^ S
    have hW_L : (4 * κ + 12) * n * L ≤ W := hW
    have hL_pos : 1 ≤ L := Nat.succ_pos _
    have hn_lt : n < 2 ^ L := Nat.lt_log2_self
    have h12n_W : 12 * n ≤ W := calc
      12 * n = 12 * n * 1 := by ring
      _ ≤ (4 * κ + 12) * n * L :=
        Nat.mul_le_mul (Nat.mul_le_mul_right n (by omega)) hL_pos
      _ ≤ W := hW_L
    have h12L_W : 12 * L ≤ W := calc
      12 * L = 12 * 1 * L := by ring
      _ ≤ (4 * κ + 12) * n * L :=
        Nat.mul_le_mul_right L (Nat.mul_le_mul (by omega) hn_pos)
      _ ≤ W := hW_L
    have hScratchW : 2 * (100 + 4 * n + 1) ≤ 2 ^ W := by
      have h11 : 11 + n ≤ W := by omega
      have hpow : 2 ^ (11 + n) ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) h11
      have h2_11 : 2 ^ (11 + n) = 2048 * 2 ^ n := by rw [pow_add]; rfl
      have hn_2n : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    have hSL_le : S ≤ (2 * κ + 4) * L := by
      calc
        S = (2 * κ + 1) * L + 3 := rfl
        _ ≤ (2 * κ + 1) * L + 3 * L := Nat.add_le_add_left (by omega) _
        _ = (2 * κ + 4) * L := by ring
    have hKronW : (2 * n - 1) * S ≤ W := by
      calc
        (2 * n - 1) * S ≤ (2 * n) * ((2 * κ + 4) * L) :=
          Nat.mul_le_mul (by omega) hSL_le
        _ = (4 * κ + 8) * n * L := by ring
        _ ≤ (4 * κ + 12) * n * L :=
          Nat.mul_le_mul_right L (Nat.mul_le_mul_right n (by omega))
        _ ≤ W := hW_L
    have hS_lt_W : S < W := by
      have hle : S + 1 ≤ W := calc
        S + 1 = (2 * κ + 1) * L + 4 := rfl
        _ ≤ (2 * κ + 1) * L + 4 * L := Nat.add_le_add_left (by omega) _
        _ = (2 * κ + 5) * 1 * L := by ring
        _ ≤ (4 * κ + 12) * n * L :=
          Nat.mul_le_mul_right L (Nat.mul_le_mul (by omega) hn_pos)
        _ ≤ W := hW_L
      omega
    have hShift_lt : (n - 1) * S < 2 ^ W := by
      have hle : (n - 1) * S ≤ W := le_trans (Nat.mul_le_mul_right S (by omega)) hKronW
      exact lt_of_le_of_lt hle Nat.lt_two_pow_self
    have h4n_W : 2 * (4 * (2 ^ L) + 2) ≤ 2 ^ W := by
      have hL4 : L + 4 ≤ W := by omega
      have hpow : 2 ^ (L + 4) ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hL4
      have hexp : 2 ^ (L + 4) = 16 * 2 ^ L := by rw [pow_add]; ring
      have h2L_pos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      omega
    have hAddrW : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W := by
      have h6L : 6 * L ≤ W := by omega
      have hpow6 : (2 ^ L) ^ 6 ≤ 2 ^ W := by
        rw [← pow_mul, mul_comm L 6]
        exact Nat.pow_le_pow_right (by omega) h6L
      refine le_trans ?_ hpow6
      have h2L : 2 ≤ 2 ^ L := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL_pos
      have hc1 : 8 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left h2L 3
      have hc2 : n ^ 2 + 1 ≤ (2 ^ L) ^ 2 := by nlinarith
      have h6_exp : (2 ^ L) ^ 6 = (2 ^ L) ^ 3 * (2 ^ L) ^ 2 * 2 ^ L := by ring
      nlinarith
    have hNW : 2 * (n + 1) ≤ 2 ^ W := by
      have : n + 1 ≤ 3 * n ^ 2 + 2 := by nlinarith
      omega
    have hM_ge_nk : n ^ κ ≤ M := by
      calc
        n ^ κ ≤ (2 ^ L) ^ κ := Nat.pow_le_pow_left hn_lt.le κ
        _ = M := by dsimp [M]; rw [← pow_mul, mul_comm]
    have hA : ∀ i k, (A i k).natAbs ≤ M := fun i k => le_trans (hA_raw i k) hM_ge_nk
    have hB : ∀ k j, (B k j).natAbs ≤ M := fun k j => le_trans (hB_raw k j) hM_ge_nk
    have hS_bound : n * (2 * M) ^ 2 < 2 ^ S := by
      have hM2 : M ^ 2 = 2 ^ (2 * κ * L) := by
        dsimp [M]; rw [← pow_mul]; congr 1; ring
      calc
        n * (2 * M) ^ 2 = 4 * (n * M ^ 2) := by ring
        _ < 4 * (2 ^ L * M ^ 2) := by
          have hpos : 0 < M ^ 2 := by positivity
          nlinarith
        _ = 2 ^ ((2 * κ + 1) * L + 2) := by
          rw [hM2, show (4 : ℕ) = 2 ^ 2 from rfl, ← mul_assoc, ← pow_add, ← pow_add]
          congr 1; ring
        _ < 2 ^ S := Nat.pow_lt_pow_right (by omega) (by dsimp [S]; omega)
    have hValW : 2 * (n * M ^ 2 + 1) ≤ 2 ^ W := by
      have h4 : n * (2 * M) ^ 2 = 4 * (n * M ^ 2) := by ring
      have hM_pos : 1 ≤ M ^ 2 := by rw [sq]; exact Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
      have hnm2_pos : 1 ≤ n * M ^ 2 := Nat.mul_pos hn_pos hM_pos
      have hle_S : 2 * (n * M ^ 2 + 1) ≤ 2 ^ S := by omega
      exact le_trans hle_S (Nat.pow_le_pow_right (by omega) hS_lt_W.le)
    -- Step 1 (`pc = 0 → 19` in `15 + 5 * Nat.log2 n` steps): `execStd_quadLogPrefix`.
    let P_after19 := quadParamSetup κ ++ quadLoop1 κ ++ quadLoop2 κ ++ quadLoop3 κ ++ [.accept]
    have hP_eq19 : P = quadLogPrefix ++ P_after19 := by
      dsimp [P, uniformQuadraticMatMulProg, quadPre3, quadPre2, quadPre1, P_after19]
      simp [List.append_assoc]
    obtain ⟨m₁₉, hstep19, hz19, h1_19, hN19, hN2_19, hBB19, hBO19, hL19, hmem19⟩ :=
      execStd_quadLogPrefix P_after19 hn_pos h4n_W m₀ hm₀_0
    -- Step 2 (`pc = 19 → 32` in `13` steps): `quadParamSetup κ`.
    obtain ⟨m₃₂, hrun_setup, hc₃₂⟩ :=
      runStraightLine_quadParamSetup hn_pos hS_lt_W m₀ m₁₉
        hz19 h1_19 hN19 hN2_19 hBB19 hBO19 hL19 hmem19
    have hstep32 : ∀ t_rem : ℕ,
        execStd P (13 + t_rem) 19 m₁₉ = execStd P t_rem 32 m₃₂ := fun t_rem => by
      have hP32 : P = quadLogPrefix ++ (quadParamSetup κ) ++
          (quadLoop1 κ ++ quadLoop2 κ ++ quadLoop3 κ ++ [StdInstr.accept]) := by
        dsimp [P, uniformQuadraticMatMulProg, quadPre3, quadPre2, quadPre1]
        simp [List.append_assoc]
      have hblk := execStd_straightLine_block quadLogPrefix (quadParamSetup κ)
        (quadLoop1 κ ++ quadLoop2 κ ++ quadLoop3 κ ++ [StdInstr.accept])
        t_rem m₁₉ m₃₂ hrun_setup
      have hl1 : quadLogPrefix.length = 19 := rfl
      have hl2 : (quadParamSetup κ).length = 13 := rfl
      rw [hl1, hl2] at hblk
      rw [hP32]; exact hblk
    -- Step 3 (`pc = 32 → 59` in `1 + n * (14 + 12 * n)` steps): `quadLoop1 κ` packs all `n` rows.
    let RowPacked (i_lim : ℕ) (m : Int → BitVec W) : Prop :=
      ∀ i' : ℕ, (hi' : i' < i_lim) → (hi'_n : i' < n) →
        m (addrRowPack i') = BitVec.ofNat W
          (∑ u : Fin n, (A ⟨i', hi'_n⟩ u + (M : Int)).toNat * R ^ u.1) ∧
        m (addrRowSum n i') = BitVec.ofNat W
          (∑ u : Fin n, (A ⟨i', hi'_n⟩ u + (M : Int)).toNat)
    let InvL1 (i : ℕ) (m : Int → BitVec W) : Prop :=
      QuadConsts W n κ m₀ m ∧
      m qI = BitVec.ofInt W (i : Int) ∧
      RowPacked i m
    let body1 := [StdInstr.const qPack 0, StdInstr.const qSum 0, StdInstr.const qPow 1] ++
      countedLoopStd qK qOne qN qCond 36 quadRowInnerBody ++ quadRowStoreTail
    have hlen_pre1 : (quadPre1 κ).length = 32 := rfl
    have hP_L1 : P = quadPre1 κ ++
        countedLoopStd qI qOne qN qCond (quadPre1 κ).length body1 ++
        (quadLoop2 κ ++ quadLoop3 κ ++ [StdInstr.accept]) := by
      dsimp [P, uniformQuadraticMatMulProg, quadPre3, quadPre2, quadLoop1, body1]
      simp [hlen_pre1, List.append_assoc]
    obtain ⟨m₅₉, hInv₅₉, hrun_L1⟩ :=
      execStd_counted_loop (quadPre1 κ) body1 (quadLoop2 κ ++ quadLoop3 κ ++ [StdInstr.accept])
        qI qOne qN qCond (by decide) (by decide) (by decide) (by decide) (by decide)
        (N := n) (t_body := 11 + 12 * n) hn_pos hNW InvL1
        (fun i m _ hinv => ⟨hinv.2.1, hinv.1.one, hinv.1.vN⟩)
        (fun i m_i hi_lt hinv_i => by
          rcases hinv_i with ⟨hc_i, hmI_i, hrows_i⟩
          let P_L1_full := quadPre1 κ ++
            countedLoopStd qI qOne qN qCond (quadPre1 κ).length body1 ++
            (quadLoop2 κ ++ quadLoop3 κ ++ [StdInstr.accept])
          -- 3 const instructions (`pc = 33 → 36`).
          let init3 : List StdInstr := [.const qPack 0, .const qSum 0, .const qPow 1]
          let m_i3 := qUpd (qUpd (qUpd m_i qPack (BitVec.ofNat W 0))
            qSum (BitVec.ofNat W 0)) qPow (BitVec.ofNat W 1)
          have hrun_i3 : runStraightLine init3 m_i = some m_i3 := rfl
          let P₀_K1 := quadPre1 κ ++ [StdInstr.sub qI qOne qOne] ++ init3
          let P₂_K1 := quadRowStoreTail ++
            [StdInstr.add qI qI qOne, StdInstr.sub qCond qI qN,
             StdInstr.bltz qCond ((quadPre1 κ).length + 1)] ++
            (quadLoop2 κ ++ quadLoop3 κ ++ [StdInstr.accept])
          have hlen_P0K1 : P₀_K1.length = 36 := rfl
          have hP_K1 : P_L1_full = P₀_K1 ++
              countedLoopStd qK qOne qN qCond P₀_K1.length quadRowInnerBody ++ P₂_K1 := by
            rw [hlen_P0K1]
            dsimp [P_L1_full, P₀_K1, P₂_K1, body1, countedLoopStd, init3]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          -- Inner `qK` loop (`pc = 36 → 49` in `1 + 12 * n` steps).
          let InvK1 (k : ℕ) (m : Int → BitVec W) : Prop :=
            QuadConsts W n κ m₀ m ∧
            m qI = BitVec.ofInt W (i : Int) ∧
            m qK = BitVec.ofInt W (k : Int) ∧
            m qPack = BitVec.ofNat W
              (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 < k),
                (A ⟨i, hi_lt⟩ u + (M : Int)).toNat * R ^ u.1) ∧
            m qSum = BitVec.ofNat W
              (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 < k),
                (A ⟨i, hi_lt⟩ u + (M : Int)).toNat) ∧
            m qPow = BitVec.ofNat W (R ^ k) ∧
            RowPacked i m
          obtain ⟨m_kend, hInv_kend, hrun_K1⟩ :=
            execStd_counted_loop P₀_K1 quadRowInnerBody P₂_K1
              qK qOne qN qCond (by decide) (by decide) (by decide) (by decide) (by decide)
              (N := n) (t_body := 9) hn_pos hNW InvK1
              (fun k m _ hinv => ⟨hinv.2.2.1, hinv.1.one, hinv.1.vN⟩)
              (fun k m_k hk_lt hinv_k => by
                rcases hinv_k with ⟨hc_k, hmI_k, hmK_k, hmPk_k, hmSm_k, hmPw_k, hrows_k⟩
                obtain ⟨m_kb, hrun_kb, hc_kb, hmPk_b, hmSm_b, hmPw_b, hpres_kb⟩ :=
                  step_quadRowInnerBody hAddrW m_k hc_k hi_lt hk_lt (hA ⟨i, hi_lt⟩ ⟨k, hk_lt⟩)
                    hmI_k hmK_k hmPk_k hmSm_k hmPw_k
                refine ⟨m_kb, fun t_rem => ?_,
                  (hpres_kb qK (Or.inr (by q_omega))).trans hmK_k, hc_kb.one, hc_kb.vN, ?_⟩
                · have hblk := execStd_straightLine_block
                    (P₀_K1 ++ [StdInstr.sub qK qOne qOne]) quadRowInnerBody
                    ([StdInstr.add qK qK qOne, StdInstr.sub qCond qK qN,
                      StdInstr.bltz qCond (P₀_K1.length + 1)] ++ P₂_K1)
                    t_rem m_k m_kb hrun_kb
                  have hl_rib : quadRowInnerBody.length = 9 := rfl
                  have hpc_rib : (P₀_K1 ++ [StdInstr.sub qK qOne qOne]).length =
                      P₀_K1.length + 1 := by simp
                  rw [hpc_rib, hl_rib] at hblk
                  dsimp only [countedLoopStd]
                  rw [hl_rib]
                  simp only [List.append_assoc] at hblk ⊢
                  exact hblk
                · let kFin : Fin n := ⟨k, hk_lt⟩
                  have hfilt : (Finset.univ.filter fun u : Fin n => u.1 < k + 1) =
                      insert kFin (Finset.univ.filter fun u : Fin n => u.1 < k) := by
                    ext u
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_insert, Fin.ext_iff, kFin]; omega
                  have hnotMem : kFin ∉ (Finset.univ.filter fun u : Fin n => u.1 < k) := by
                    simp [kFin]
                  have hc_upd : QuadConsts W n κ m₀
                      (qUpd (qUpd m_kb qK (BitVec.ofInt W ((k + 1 : ℕ) : Int)))
                        qCond (BitVec.ofInt W (((k + 1 : ℕ) : Int) - (n : Int)))) :=
                    (hc_kb.upd qK _ (Or.inl (by q_omega))).upd qCond _ (Or.inr (Or.inl rfl))
                  change InvK1 (k + 1)
                    (qUpd (qUpd m_kb qK (BitVec.ofInt W ((k + 1 : ℕ) : Int)))
                      qCond (BitVec.ofInt W (((k + 1 : ℕ) : Int) - (n : Int))))
                  refine ⟨hc_upd, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · q_upd0; exact (hpres_kb qI (Or.inr (by q_omega))).trans hmI_k
                  · q_upd0
                  · q_upd0; rw [hmPk_b, hfilt, Finset.sum_insert hnotMem, add_comm]
                  · q_upd0; rw [hmSm_b, hfilt, Finset.sum_insert hnotMem, add_comm]
                  · q_upd0; rw [hmPw_b]; exact congrArg (BitVec.ofNat W) (pow_succ R k).symm
                  · intro i' hi' hi'_n
                    q_upd0
                    rw [hpres_kb _ (Or.inl (by q_omega)), hpres_kb _ (Or.inl (by q_omega))]
                    exact hrows_k i' hi' hi'_n)
              m_i3
              (by dsimp only [m_i3]; q_upd0; exact hc_i.one)
              (by
                change InvK1 0 (qUpd m_i3 qK (BitVec.ofInt W 0))
                have hc3 : QuadConsts W n κ m₀ (qUpd m_i3 qK (BitVec.ofInt W 0)) :=
                  (((hc_i.upd qPack _ (Or.inl (by q_omega))).upd qSum _
                    (Or.inl (by q_omega))).upd qPow _ (Or.inl (by q_omega))).upd qK _
                    (Or.inl (by q_omega))
                refine ⟨hc3, ?_, qUpd_same _ _ _, ?_, ?_, ?_, ?_⟩
                · dsimp only [m_i3]; q_upd0; exact hmI_i
                · dsimp only [m_i3]; q_upd0; simp
                · dsimp only [m_i3]; q_upd0; simp
                · dsimp only [m_i3]; q_upd0
                · intro i' hi' hi'_n
                  dsimp only [m_i3]; q_upd0
                  exact hrows_i i' hi' hi'_n)
          -- Store tail (`pc = 49 → 56` in `7` steps).
          rcases hInv_kend with ⟨hc_ke, hmI_ke, _, hmPk_ke, hmSm_ke, _, hrows_ke⟩
          have hfilt_all : (Finset.univ.filter fun u : Fin n => u.1 < n) = Finset.univ := by
            ext u; simp
          rw [hfilt_all] at hmPk_ke hmSm_ke
          obtain ⟨m_st1, hrun_st1, hc_st1, hmI_st1, hRP_i, hRS_i, hpres_st1⟩ :=
            step_quadRowStoreTail hScratchW m_kend hc_ke hi_lt hmI_ke
          refine ⟨m_st1, fun t_rem => ?_, hmI_st1, hc_st1.one, hc_st1.vN, ?_⟩
          · change execStd P_L1_full ((11 + 12 * n) + t_rem) ((quadPre1 κ).length + 1) m_i =
              execStd P_L1_full t_rem ((quadPre1 κ).length + 1 + body1.length) m_st1
            have ht_eq : (11 + 12 * n) + t_rem = 3 + ((1 + n * (9 + 3)) + (7 + t_rem)) := by ring
            have hl_b1 : body1.length = 23 := rfl
            rw [hlen_pre1, hl_b1, ht_eq]
            have hblk0 := execStd_straightLine_block
              (quadPre1 κ ++ [StdInstr.sub qI qOne qOne]) init3
              (countedLoopStd qK qOne qN qCond 36 quadRowInnerBody ++ P₂_K1)
              ((1 + n * (9 + 3)) + (7 + t_rem)) m_i m_i3 hrun_i3
            have hl_p0 : (quadPre1 κ ++ [StdInstr.sub qI qOne qOne]).length = 33 := rfl
            have hl_i3 : init3.length = 3 := rfl
            rw [hl_p0, hl_i3] at hblk0
            have hP0_eq : P_L1_full = (quadPre1 κ ++ [StdInstr.sub qI qOne qOne]) ++ init3 ++
                (countedLoopStd qK qOne qN qCond 36 quadRowInnerBody ++ P₂_K1) := by
              rw [hP_K1, hlen_P0K1]; dsimp [P₀_K1]; simp only [List.append_assoc]
            rw [hP0_eq]; rw [hblk0]
            rw [← hP0_eq, hP_K1, show 33 + 3 = P₀_K1.length from hlen_P0K1.symm, hrun_K1 (7 + t_rem)]
            have hblk_st := execStd_straightLine_block
              (P₀_K1 ++ countedLoopStd qK qOne qN qCond P₀_K1.length quadRowInnerBody)
              quadRowStoreTail
              ([StdInstr.add qI qI qOne, StdInstr.sub qCond qI qN,
                StdInstr.bltz qCond ((quadPre1 κ).length + 1)] ++
                (quadLoop2 κ ++ quadLoop3 κ ++ [StdInstr.accept]))
              t_rem m_kend m_st1 hrun_st1
            have hl_rib : quadRowInnerBody.length = 9 := rfl
            have hl_rst : quadRowStoreTail.length = 7 := rfl
            have hpc_st1 :
                (P₀_K1 ++ countedLoopStd qK qOne qN qCond P₀_K1.length quadRowInnerBody).length =
                  P₀_K1.length + (quadRowInnerBody.length + 4) := by simp
            rw [hpc_st1, hl_rst] at hblk_st
            have hpc_end1 : P₀_K1.length + (quadRowInnerBody.length + 4) + 7 = 32 + 1 + 23 := by
              rw [hlen_P0K1, hl_rib]
            rw [hpc_end1] at hblk_st
            dsimp only [P₂_K1]
            simp only [List.append_assoc] at hblk_st ⊢
            exact hblk_st
          · change InvL1 (i + 1)
              (qUpd (qUpd m_st1 qI (BitVec.ofInt W ((i + 1 : ℕ) : Int)))
                qCond (BitVec.ofInt W (((i + 1 : ℕ) : Int) - (n : Int))))
            refine ⟨(hc_st1.upd qI _ (Or.inl (by q_omega))).upd qCond _ (Or.inr (Or.inl rfl)),
              by q_upd0, ?_⟩
            intro i' hi' hi'_n
            q_upd0
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt_i | rfl
            · rw [hpres_st1 _ (by q_omega) (by q_omega) (Or.inl (by q_omega)),
                hpres_st1 _ (by q_omega) (by q_omega) (Or.inl (by q_omega))]
              exact hrows_ke i' hlt_i hi'_n
            · exact ⟨hRP_i.trans hmPk_ke, hRS_i.trans hmSm_ke⟩)
        m₃₂
        hc₃₂.one
        (by
          change InvL1 0 (qUpd m₃₂ qI (BitVec.ofInt W 0))
          exact ⟨hc₃₂.upd qI _ (Or.inl (by q_omega)), qUpd_same _ _ _,
            fun _ h => (Nat.not_lt_zero _ h).elim⟩)
    -- Step 4 (`pc = 59 → 89` in `1 + n * (16 + 14 * n)` steps): `quadLoop2 κ` packs all `n` cols.
    rcases hInv₅₉ with ⟨hc₅₉, _, hrows_all⟩
    let ColPacked (j_lim : ℕ) (m : Int → BitVec W) : Prop :=
      ∀ j' : ℕ, (hj' : j' < j_lim) → (hj'_n : j' < n) →
        m (addrColPack n j') = BitVec.ofNat W
          (∑ u : Fin n, (B ⟨n - 1 - u.1, by omega⟩ ⟨j', hj'_n⟩ + (M : Int)).toNat * R ^ u.1) ∧
        m (addrColSum n j') = BitVec.ofNat W
          (∑ u : Fin n, (B ⟨n - 1 - u.1, by omega⟩ ⟨j', hj'_n⟩ + (M : Int)).toNat)
    let InvL2 (j : ℕ) (m : Int → BitVec W) : Prop :=
      QuadConsts W n κ m₀ m ∧
      m qJ = BitVec.ofInt W (j : Int) ∧
      RowPacked n m ∧
      ColPacked j m
    let body2 := [StdInstr.const qPack 0, StdInstr.const qSum 0, StdInstr.const qPow 1] ++
      countedLoopStd qK qOne qN qCond 63 quadColInnerBody ++ quadColStoreTail
    have hlen_pre2 : (quadPre2 κ).length = 59 := rfl
    have hP_L2 : P = quadPre2 κ ++
        countedLoopStd qJ qOne qN qCond (quadPre2 κ).length body2 ++
        (quadLoop3 κ ++ [StdInstr.accept]) := by
      dsimp [P, uniformQuadraticMatMulProg, quadPre3, quadLoop2, body2]
      simp [hlen_pre2, List.append_assoc]
    obtain ⟨m₈₉, hInv₈₉, hrun_L2⟩ :=
      execStd_counted_loop (quadPre2 κ) body2 (quadLoop3 κ ++ [StdInstr.accept])
        qJ qOne qN qCond (by decide) (by decide) (by decide) (by decide) (by decide)
        (N := n) (t_body := 13 + 14 * n) hn_pos hNW InvL2
        (fun j m _ hinv => ⟨hinv.2.1, hinv.1.one, hinv.1.vN⟩)
        (fun j m_j hj_lt hinv_j => by
          rcases hinv_j with ⟨hc_j, hmJ_j, hrows_j, hcols_j⟩
          let P_L2_full := quadPre2 κ ++
            countedLoopStd qJ qOne qN qCond (quadPre2 κ).length body2 ++
            (quadLoop3 κ ++ [StdInstr.accept])
          let init3 : List StdInstr := [.const qPack 0, .const qSum 0, .const qPow 1]
          let m_j3 := qUpd (qUpd (qUpd m_j qPack (BitVec.ofNat W 0))
            qSum (BitVec.ofNat W 0)) qPow (BitVec.ofNat W 1)
          have hrun_j3 : runStraightLine init3 m_j = some m_j3 := rfl
          let P₀_K2 := quadPre2 κ ++ [StdInstr.sub qJ qOne qOne] ++ init3
          let P₂_K2 := quadColStoreTail ++
            [StdInstr.add qJ qJ qOne, StdInstr.sub qCond qJ qN,
             StdInstr.bltz qCond ((quadPre2 κ).length + 1)] ++
            (quadLoop3 κ ++ [StdInstr.accept])
          have hlen_P0K2 : P₀_K2.length = 63 := rfl
          have hP_K2 : P_L2_full = P₀_K2 ++
              countedLoopStd qK qOne qN qCond P₀_K2.length quadColInnerBody ++ P₂_K2 := by
            rw [hlen_P0K2]
            dsimp [P_L2_full, P₀_K2, P₂_K2, body2, countedLoopStd, init3]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          let InvK2 (k : ℕ) (m : Int → BitVec W) : Prop :=
            QuadConsts W n κ m₀ m ∧
            m qJ = BitVec.ofInt W (j : Int) ∧
            m qK = BitVec.ofInt W (k : Int) ∧
            m qPack = BitVec.ofNat W
              (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 < k),
                (B ⟨n - 1 - u.1, by omega⟩ ⟨j, hj_lt⟩ + (M : Int)).toNat * R ^ u.1) ∧
            m qSum = BitVec.ofNat W
              (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 < k),
                (B ⟨n - 1 - u.1, by omega⟩ ⟨j, hj_lt⟩ + (M : Int)).toNat) ∧
            m qPow = BitVec.ofNat W (R ^ k) ∧
            RowPacked n m ∧
            ColPacked j m
          obtain ⟨m_kend, hInv_kend, hrun_K2⟩ :=
            execStd_counted_loop P₀_K2 quadColInnerBody P₂_K2
              qK qOne qN qCond (by decide) (by decide) (by decide) (by decide) (by decide)
              (N := n) (t_body := 11) hn_pos hNW InvK2
              (fun k m _ hinv => ⟨hinv.2.2.1, hinv.1.one, hinv.1.vN⟩)
              (fun k m_k hk_lt hinv_k => by
                rcases hinv_k with ⟨hc_k, hmJ_k, hmK_k, hmPk_k, hmSm_k, hmPw_k, hrows_k, hcols_k⟩
                obtain ⟨m_kb, hrun_kb, hc_kb, hmPk_b, hmSm_b, hmPw_b, hpres_kb⟩ :=
                  step_quadColInnerBody hAddrW m_k hc_k hj_lt hk_lt
                    (hB ⟨n - 1 - k, by omega⟩ ⟨j, hj_lt⟩)
                    hmJ_k hmK_k hmPk_k hmSm_k hmPw_k
                refine ⟨m_kb, fun t_rem => ?_,
                  (hpres_kb qK (Or.inr (by q_omega))).trans hmK_k, hc_kb.one, hc_kb.vN, ?_⟩
                · have hblk := execStd_straightLine_block
                    (P₀_K2 ++ [StdInstr.sub qK qOne qOne]) quadColInnerBody
                    ([StdInstr.add qK qK qOne, StdInstr.sub qCond qK qN,
                      StdInstr.bltz qCond (P₀_K2.length + 1)] ++ P₂_K2)
                    t_rem m_k m_kb hrun_kb
                  have hl_cib : quadColInnerBody.length = 11 := rfl
                  have hpc_cib : (P₀_K2 ++ [StdInstr.sub qK qOne qOne]).length =
                      P₀_K2.length + 1 := by simp
                  rw [hpc_cib, hl_cib] at hblk
                  dsimp only [countedLoopStd]
                  rw [hl_cib]
                  simp only [List.append_assoc] at hblk ⊢
                  exact hblk
                · let kFin : Fin n := ⟨k, hk_lt⟩
                  have hfilt : (Finset.univ.filter fun u : Fin n => u.1 < k + 1) =
                      insert kFin (Finset.univ.filter fun u : Fin n => u.1 < k) := by
                    ext u
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_insert, Fin.ext_iff, kFin]; omega
                  have hnotMem : kFin ∉ (Finset.univ.filter fun u : Fin n => u.1 < k) := by
                    simp [kFin]
                  change InvK2 (k + 1)
                    (qUpd (qUpd m_kb qK (BitVec.ofInt W ((k + 1 : ℕ) : Int)))
                      qCond (BitVec.ofInt W (((k + 1 : ℕ) : Int) - (n : Int))))
                  refine ⟨(hc_kb.upd qK _ (Or.inl (by q_omega))).upd qCond _ (Or.inr (Or.inl rfl)),
                    ?_, by q_upd0, ?_, ?_, ?_, ?_, ?_⟩
                  · q_upd0; exact (hpres_kb qJ (Or.inr (by q_omega))).trans hmJ_k
                  · q_upd0; rw [hmPk_b, hfilt, Finset.sum_insert hnotMem, add_comm]
                  · q_upd0; rw [hmSm_b, hfilt, Finset.sum_insert hnotMem, add_comm]
                  · q_upd0; rw [hmPw_b]; exact congrArg (BitVec.ofNat W) (pow_succ R k).symm
                  · intro i' hi' hi'_n
                    q_upd0
                    rw [hpres_kb _ (Or.inl (by q_omega)), hpres_kb _ (Or.inl (by q_omega))]
                    exact hrows_k i' hi' hi'_n
                  · intro j' hj' hj'_n
                    q_upd0
                    rw [hpres_kb _ (Or.inl (by q_omega)), hpres_kb _ (Or.inl (by q_omega))]
                    exact hcols_k j' hj' hj'_n)
              m_j3
              (by dsimp only [m_j3]; q_upd0; exact hc_j.one)
              (by
                change InvK2 0 (qUpd m_j3 qK (BitVec.ofInt W 0))
                have hc3 : QuadConsts W n κ m₀ (qUpd m_j3 qK (BitVec.ofInt W 0)) :=
                  (((hc_j.upd qPack _ (Or.inl (by q_omega))).upd qSum _
                    (Or.inl (by q_omega))).upd qPow _ (Or.inl (by q_omega))).upd qK _
                    (Or.inl (by q_omega))
                refine ⟨hc3, ?_, qUpd_same _ _ _, ?_, ?_, ?_, ?_, ?_⟩
                · dsimp only [m_j3]; q_upd0; exact hmJ_j
                · dsimp only [m_j3]; q_upd0; simp
                · dsimp only [m_j3]; q_upd0; simp
                · dsimp only [m_j3]; q_upd0
                · intro i' hi' hi'_n
                  dsimp only [m_j3]; q_upd0
                  exact hrows_j i' hi' hi'_n
                · intro j' hj' hj'_n
                  dsimp only [m_j3]; q_upd0
                  exact hcols_j j' hj' hj'_n)
          rcases hInv_kend with ⟨hc_ke, hmJ_ke, _, hmPk_ke, hmSm_ke, _, hrows_ke, hcols_ke⟩
          have hfilt_all : (Finset.univ.filter fun u : Fin n => u.1 < n) = Finset.univ := by
            ext u; simp
          rw [hfilt_all] at hmPk_ke hmSm_ke
          obtain ⟨m_st2, hrun_st2, hc_st2, hmJ_st2, hCP_j, hCS_j, hpres_st2⟩ :=
            step_quadColStoreTail hScratchW m_kend hc_ke hj_lt hmJ_ke
          refine ⟨m_st2, fun t_rem => ?_, hmJ_st2, hc_st2.one, hc_st2.vN, ?_⟩
          · change execStd P_L2_full ((13 + 14 * n) + t_rem) ((quadPre2 κ).length + 1) m_j =
              execStd P_L2_full t_rem ((quadPre2 κ).length + 1 + body2.length) m_st2
            have ht_eq : (13 + 14 * n) + t_rem = 3 + ((1 + n * (11 + 3)) + (9 + t_rem)) := by ring
            have hl_b2 : body2.length = 27 := rfl
            rw [hlen_pre2, hl_b2, ht_eq]
            have hblk0 := execStd_straightLine_block
              (quadPre2 κ ++ [StdInstr.sub qJ qOne qOne]) init3
              (countedLoopStd qK qOne qN qCond 63 quadColInnerBody ++ P₂_K2)
              ((1 + n * (11 + 3)) + (9 + t_rem)) m_j m_j3 hrun_j3
            have hl_p0 : (quadPre2 κ ++ [StdInstr.sub qJ qOne qOne]).length = 60 := rfl
            have hl_i3 : init3.length = 3 := rfl
            rw [hl_p0, hl_i3] at hblk0
            have hP0_eq : P_L2_full = (quadPre2 κ ++ [StdInstr.sub qJ qOne qOne]) ++ init3 ++
                (countedLoopStd qK qOne qN qCond 63 quadColInnerBody ++ P₂_K2) := by
              rw [hP_K2, hlen_P0K2]; dsimp [P₀_K2]; simp only [List.append_assoc]
            rw [hP0_eq]; rw [hblk0]
            rw [← hP0_eq, hP_K2, show 60 + 3 = P₀_K2.length from hlen_P0K2.symm, hrun_K2 (9 + t_rem)]
            have hblk_st := execStd_straightLine_block
              (P₀_K2 ++ countedLoopStd qK qOne qN qCond P₀_K2.length quadColInnerBody)
              quadColStoreTail
              ([StdInstr.add qJ qJ qOne, StdInstr.sub qCond qJ qN,
                StdInstr.bltz qCond ((quadPre2 κ).length + 1)] ++
                (quadLoop3 κ ++ [StdInstr.accept]))
              t_rem m_kend m_st2 hrun_st2
            have hl_cib : quadColInnerBody.length = 11 := rfl
            have hl_cst : quadColStoreTail.length = 9 := rfl
            have hpc_st2 :
                (P₀_K2 ++ countedLoopStd qK qOne qN qCond P₀_K2.length quadColInnerBody).length =
                  P₀_K2.length + (quadColInnerBody.length + 4) := by simp
            rw [hpc_st2, hl_cst] at hblk_st
            have hpc_end2 : P₀_K2.length + (quadColInnerBody.length + 4) + 9 = 59 + 1 + 27 := by
              rw [hlen_P0K2, hl_cib]
            rw [hpc_end2] at hblk_st
            dsimp only [P₂_K2]
            simp only [List.append_assoc] at hblk_st ⊢
            exact hblk_st
          · change InvL2 (j + 1)
              (qUpd (qUpd m_st2 qJ (BitVec.ofInt W ((j + 1 : ℕ) : Int)))
                qCond (BitVec.ofInt W (((j + 1 : ℕ) : Int) - (n : Int))))
            refine ⟨(hc_st2.upd qJ _ (Or.inl (by q_omega))).upd qCond _ (Or.inr (Or.inl rfl)),
              by q_upd0, ?_, ?_⟩
            · intro i' hi' hi'_n
              q_upd0
              rw [hpres_st2 _ (by q_omega) (by q_omega) (Or.inl (by q_omega)),
                hpres_st2 _ (by q_omega) (by q_omega) (Or.inl (by q_omega))]
              exact hrows_ke i' hi' hi'_n
            · intro j' hj' hj'_n
              q_upd0
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt_j | rfl
              · rw [hpres_st2 _ (by q_omega) (by q_omega) (Or.inl (by q_omega)),
                  hpres_st2 _ (by q_omega) (by q_omega) (Or.inl (by q_omega))]
                exact hcols_ke j' hlt_j hj'_n
              · exact ⟨hCP_j.trans hmPk_ke, hCS_j.trans hmSm_ke⟩)
        m₅₉
        hc₅₉.one
        (by
          change InvL2 0 (qUpd m₅₉ qJ (BitVec.ofInt W 0))
          refine ⟨hc₅₉.upd qJ _ (Or.inl (by q_omega)), qUpd_same _ _ _, ?_,
            fun _ h => (Nat.not_lt_zero _ h).elim⟩
          intro i' hi' hi'_n
          q_upd0
          exact hrows_all i' hi' hi'_n)
    -- Step 5 (`pc = 89 → 129` in `1 + n * ((1 + 35 * n) + 3)` steps): `quadLoop3 κ` extracts all `n²` entries!
    rcases hInv₈₉ with ⟨hc₈₉, _, hrows₈₉, hcols₈₉⟩
    let body3 := countedLoopStd qJ qOne qN qCond 91 quadExtractBody
    have hlen_pre3 : (quadPre3 κ).length = 90 := rfl
    have hP_L3 : P = quadPre3 κ ++
        countedLoopStd qI qOne qN qCond (quadPre3 κ).length body3 ++
        [StdInstr.accept] := by
      dsimp [P, uniformQuadraticMatMulProg, quadLoop3, body3]
      simp [hlen_pre3, List.append_assoc]
    let InvL3 (i : ℕ) (m : Int → BitVec W) : Prop :=
      QuadConsts W n κ m₀ m ∧
      m qI = BitVec.ofInt W (i : Int) ∧
      RowPacked n m ∧
      ColPacked n m ∧
      ∀ (i' j' : Fin n), i'.1 < i →
        m (((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int)) =
          BitVec.ofInt W (∑ k : Fin n, A i' k * B k j')
    obtain ⟨m_done, hInv_done, hrun_L3⟩ :=
      execStd_counted_loop (quadPre3 κ) body3 [StdInstr.accept]
        qI qOne qN qCond (by decide) (by decide) (by decide) (by decide) (by decide)
        (N := n) (t_body := 1 + 35 * n) hn_pos hNW InvL3
        (fun i m _ hinv => ⟨hinv.2.1, hinv.1.one, hinv.1.vN⟩)
        (fun i m_i hi_lt hinv_i => by
          rcases hinv_i with ⟨hc_i, hmI_i, hrows_i, hcols_i, hout_i⟩
          let P₀_J3 := quadPre3 κ ++ [StdInstr.sub qI qOne qOne]
          let P₂_J3 := [StdInstr.add qI qI qOne, StdInstr.sub qCond qI qN,
            StdInstr.bltz qCond ((quadPre3 κ).length + 1), StdInstr.accept]
          have hlen_P0J3 : P₀_J3.length = 91 := rfl
          have hP_J3 : quadPre3 κ ++
              countedLoopStd qI qOne qN qCond (quadPre3 κ).length body3 ++ [StdInstr.accept] =
              P₀_J3 ++ countedLoopStd qJ qOne qN qCond P₀_J3.length quadExtractBody ++ P₂_J3 := by
            rw [hlen_P0J3]
            dsimp [P₀_J3, P₂_J3, body3, countedLoopStd]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          let InvJ3 (j : ℕ) (m : Int → BitVec W) : Prop :=
            QuadConsts W n κ m₀ m ∧
            m qI = BitVec.ofInt W (i : Int) ∧
            m qJ = BitVec.ofInt W (j : Int) ∧
            RowPacked n m ∧
            ColPacked n m ∧
            (∀ (i' j' : Fin n), i'.1 < i →
              m (((1 + 2 * n * n + (i'.1 * n + j'.1) : ℕ) : Int)) =
                BitVec.ofInt W (∑ k : Fin n, A i' k * B k j')) ∧
            (∀ (j' : Fin n), j'.1 < j →
              m (((1 + 2 * n * n + (i * n + j'.1) : ℕ) : Int)) =
                BitVec.ofInt W (∑ k : Fin n, A ⟨i, hi_lt⟩ k * B k j'))
          obtain ⟨m_jend, hInv_jend, hrun_J3⟩ :=
            execStd_counted_loop P₀_J3 quadExtractBody P₂_J3
              qJ qOne qN qCond (by decide) (by decide) (by decide) (by decide) (by decide)
              (N := n) (t_body := 32) hn_pos hNW InvJ3
              (fun j m _ hinv => ⟨hinv.2.2.1, hinv.1.one, hinv.1.vN⟩)
              (fun j m_j hj_lt hinv_j => by
                rcases hinv_j with ⟨hc_j, hmI_j, hmJ_j, hrows_j, hcols_j, hout1_j, hout2_j⟩
                obtain ⟨hRP_ij, hRS_ij⟩ := hrows_j i hi_lt hi_lt
                obtain ⟨hCP_ij, hCS_ij⟩ := hcols_j j hj_lt hj_lt
                obtain ⟨m_eb, hrun_eb, hc_eb, hout_ij, hpres_eb⟩ :=
                  step_quadExtractBody hn_pos hAddrW hScratchW hKronW hShift_lt hS_bound
                    hA hB m₀ m_j hc_j hi_lt hj_lt hmI_j hmJ_j hRP_ij hRS_ij hCP_ij hCS_ij
                refine ⟨m_eb, fun t_rem => ?_,
                  (hpres_eb qJ (by q_omega) (Or.inr (by q_omega))).trans hmJ_j,
                  hc_eb.one, hc_eb.vN, ?_⟩
                · have hblk := execStd_straightLine_block
                    (P₀_J3 ++ [StdInstr.sub qJ qOne qOne]) quadExtractBody
                    ([StdInstr.add qJ qJ qOne, StdInstr.sub qCond qJ qN,
                      StdInstr.bltz qCond (P₀_J3.length + 1)] ++ P₂_J3)
                    t_rem m_j m_eb hrun_eb
                  have hl_ext : quadExtractBody.length = 32 := rfl
                  have hpc_ext : (P₀_J3 ++ [StdInstr.sub qJ qOne qOne]).length =
                      P₀_J3.length + 1 := by simp
                  rw [hpc_ext, hl_ext] at hblk
                  dsimp only [countedLoopStd]
                  rw [hl_ext]
                  simp only [List.append_assoc] at hblk ⊢
                  exact hblk
                · change InvJ3 (j + 1)
                    (qUpd (qUpd m_eb qJ (BitVec.ofInt W ((j + 1 : ℕ) : Int)))
                      qCond (BitVec.ofInt W (((j + 1 : ℕ) : Int) - (n : Int))))
                  refine ⟨(hc_eb.upd qJ _ (Or.inl (by q_omega))).upd qCond _ (Or.inr (Or.inl rfl)),
                    ?_, by q_upd0, ?_, ?_, ?_, ?_⟩
                  · q_upd0; exact (hpres_eb qI (by q_omega) (Or.inr (by q_omega))).trans hmI_j
                  · intro i' hi' hi'_n
                    q_upd0
                    rw [hpres_eb _ (by q_omega) (Or.inl (by q_omega)),
                      hpres_eb _ (by q_omega) (Or.inl (by q_omega))]
                    exact hrows_j i' hi' hi'_n
                  · intro j' hj' hj'_n
                    q_upd0
                    rw [hpres_eb _ (by q_omega) (Or.inl (by q_omega)),
                      hpres_eb _ (by q_omega) (Or.inl (by q_omega))]
                    exact hcols_j j' hj' hj'_n
                  · intro i' j' hi'
                    have hlt_c : i'.1 * n + j'.1 < i * n := by
                      calc
                        i'.1 * n + j'.1 < i'.1 * n + n := Nat.add_lt_add_left j'.2 (i'.1 * n)
                        _ = (i'.1 + 1) * n := by ring
                        _ ≤ i * n := Nat.mul_le_mul_right n hi'
                    q_upd0
                    rw [hpres_eb _ (by omega) (Or.inr (by omega))]
                    exact hout1_j i' j' hi'
                  · intro j' hj'
                    q_upd0
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt_j | heq_j
                    · rw [hpres_eb _ (by omega) (Or.inr (by omega))]
                      exact hout2_j j' hlt_j
                    · have hj_eq : j' = ⟨j, hj_lt⟩ := Fin.ext heq_j
                      subst hj_eq
                      exact hout_ij)
              m_i
              hc_i.one
              (by
                change InvJ3 0 (qUpd m_i qJ (BitVec.ofInt W 0))
                refine ⟨hc_i.upd qJ _ (Or.inl (by q_omega)),
                  by q_upd0; exact hmI_i,
                  qUpd_same _ _ _, ?_, ?_, ?_, fun _ h => (Nat.not_lt_zero _ h).elim⟩
                · intro i' hi' hi'_n
                  q_upd0
                  exact hrows_i i' hi' hi'_n
                · intro j' hj' hj'_n
                  q_upd0
                  exact hcols_i j' hj' hj'_n
                · intro i' j' hi'
                  q_upd0
                  exact hout_i i' j' hi')
          rcases hInv_jend with ⟨hc_je, hmI_je, _, hrows_je, hcols_je, hout1_je, hout2_je⟩
          refine ⟨m_jend, fun t_rem => ?_, hmI_je, hc_je.one, hc_je.vN, ?_⟩
          · have h91_lhs : (quadPre3 κ).length + 1 = P₀_J3.length := by rw [hlen_pre3, hlen_P0J3]
            have h91_rhs : body3.length = quadExtractBody.length + 4 := rfl
            have ht_j3 : (1 + 35 * n) + t_rem = (1 + n * (32 + 3)) + t_rem := by ring
            rw [hP_J3, h91_lhs, h91_rhs, ht_j3]
            exact hrun_J3 t_rem
          · change InvL3 (i + 1)
              (qUpd (qUpd m_jend qI (BitVec.ofInt W ((i + 1 : ℕ) : Int)))
                qCond (BitVec.ofInt W (((i + 1 : ℕ) : Int) - (n : Int))))
            refine ⟨(hc_je.upd qI _ (Or.inl (by q_omega))).upd qCond _ (Or.inr (Or.inl rfl)),
              by q_upd0, ?_, ?_, ?_⟩
            · intro i' hi' hi'_n
              q_upd0
              exact hrows_je i' hi' hi'_n
            · intro j' hj' hj'_n
              q_upd0
              exact hcols_je j' hj' hj'_n
            · intro i' j' hi'
              q_upd0
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt_i | heq_i
              · exact hout1_je i' j' hlt_i
              · have hi_eq : i' = ⟨i, hi_lt⟩ := Fin.ext heq_i
                subst hi_eq
                exact hout2_je j' j'.2)
        m₈₉
        hc₈₉.one
        (by
          change InvL3 0 (qUpd m₈₉ qI (BitVec.ofInt W 0))
          refine ⟨hc₈₉.upd qI _ (Or.inl (by q_omega)), qUpd_same _ _ _, ?_, ?_,
            fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
          · intro i' hi' hi'_n
            q_upd0
            exact hrows₈₉ i' hi' hi'_n
          · intro j' hj' hj'_n
            q_upd0
            exact hcols₈₉ j' hj' hj'_n)
    -- Step 6: Chain all 5 phases to `.accept` at `pc = 130`!
    let t_exact :=
      (15 + 5 * Nat.log2 n) +
      (13 +
        ((1 + n * ((11 + 12 * n) + 3)) +
          ((1 + n * ((13 + 14 * n) + 3)) +
            ((1 + n * ((1 + 35 * n) + 3)) + 1))))
    have hex_exact : execStd P t_exact 0 m₀ = some (true, m_done) := by
      dsimp only [t_exact]
      rw [hP_eq19, hstep19, ← hP_eq19, hstep32]
      rw [hP_L1, ← hlen_pre1, hrun_L1]
      have hpc59 : (quadPre1 κ).length + (body1.length + 4) = (quadPre2 κ).length := rfl
      rw [← hP_L1, hP_L2, hpc59, hrun_L2]
      have hpc90 : (quadPre2 κ).length + (body2.length + 4) = (quadPre3 κ).length := rfl
      rw [← hP_L2, hP_L3, hpc90, hrun_L3 1]
      have hget_acc :
          (quadPre3 κ ++ countedLoopStd qI qOne qN qCond (quadPre3 κ).length body3 ++
            [StdInstr.accept]).getD ((quadPre3 κ).length + (body3.length + 4)) .reject =
          .accept := rfl
      rw [execStd, hget_acc]
    have ht_le : t_exact ≤ uniformQuadraticTime n := by
      have hlog_le : Nat.log2 n ≤ n := Nat.log2_le_self n
      have hn_le_n2 : n ≤ n * n := Nat.le_mul_self n
      have hpoly : t_exact = 32 + 5 * Nat.log2 n + 34 * n + 61 * (n * n) := by
        dsimp only [t_exact]; ring
      have huq : uniformQuadraticTime n = 100 * (n * n) + 100 := by
        unfold uniformQuadraticTime; ring
      omega
    refine ⟨true, m_done, execStd_mono P ht_le 0 m₀ hex_exact,
      ⟨fun _ => trivial, fun _ => rfl⟩, ?_⟩
    intro i j
    have hlen_in : (IntMatMulProblem.input (A, B)).length = 2 * n * n := by
      dsimp [IntMatMulProblem]
      have hlen_r : ∀ M_mat : Fin n → Fin n → Int, (rowByRow M_mat).length = n * n := fun M_mat => by
        unfold rowByRow rowByRowRect
        have hg : ∀ (m : ℕ) (F : Fin m → Fin n → Int),
            ((List.ofFn fun u : Fin m => List.ofFn fun v : Fin n => F u v).flatten).length = m * n := by
          intro m; induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro F; rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
              ih (fun a b => F a.succ b), Nat.succ_mul, add_comm]
        exact hg n M_mat
      rw [List.length_append, hlen_r, hlen_r]; ring
    rw [hlen_in]
    dsimp only
    rw [hInv_done.2.2.2.2 i j i.2]
    apply toInt_ofInt_of_two_mul_le
    have hsum_abs : (∑ k : Fin n, A i k * B k j).natAbs ≤ n * M ^ 2 := by
      have hterm : ∀ k : Fin n, (A i k * B k j).natAbs ≤ M ^ 2 := fun k => by
        rw [Int.natAbs_mul, sq]
        exact Nat.mul_le_mul (hA i k) (hB k j)
      have htri : ∀ (s : Finset (Fin n)),
          (∑ k ∈ s, A i k * B k j).natAbs ≤ ∑ k ∈ s, (A i k * B k j).natAbs := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      calc
        (∑ k : Fin n, A i k * B k j).natAbs
          ≤ ∑ k : Fin n, (A i k * B k j).natAbs := htri Finset.univ
        _ ≤ ∑ _k : Fin n, M ^ 2 := Finset.sum_le_sum fun k _ => hterm k
        _ = n * M ^ 2 := by simp
    omega

/-- **Uniform Linear-Word `O(n²)` `StdInstr` Matrix-Multiplication Theorem**:
For every polynomial input bound `κ : ℕ`, the single fixed uniform `StdInstr` program
`uniformQuadraticMatMulProg κ` solves signed `n × n` integer matrix multiplication on
`[-n^κ, n^κ]`-bounded matrices in `uniformQuadraticTime n = 100 * n ^ 2 + 100` (`O(n²)`) steps at
linear word length `W ≥ (4 * κ + 12) * n * (Nat.log2 n + 1)`. -/
theorem intMatMulProblem_solvedInTimeLinearWordStd_two :
    IntMatMulProblem.SolvedInTimeLinearWordStd 2 := by
  intro κ
  refine ⟨uniformQuadraticMatMulProg κ, 4 * κ + 12, uniformQuadraticTime,
    bigO_uniformQuadraticTime, ?_⟩
  intro n ⟨A, B⟩ hin W hW
  refine uniformQuadraticMatMulProg_solves_signed hW A B (fun i k => ?_) (fun k j => ?_)
  · apply hin (A i k)
    dsimp [IntMatMulProblem]
    apply List.mem_append_left
    unfold rowByRow rowByRowRect
    rw [List.mem_flatten]
    exact ⟨List.ofFn fun v => A i v, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨k, rfl⟩⟩
  · apply hin (B k j)
    dsimp [IntMatMulProblem]
    apply List.mem_append_right
    unfold rowByRow rowByRowRect
    rw [List.mem_flatten]
    exact ⟨List.ofFn fun v => B k v, List.mem_ofFn.mpr ⟨k, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩

end TruthMines.BitLevelMatrixMultiplication

