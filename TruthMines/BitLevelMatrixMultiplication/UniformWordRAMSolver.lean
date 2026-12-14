import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import TruthMines.BitLevelMatrixMultiplication.UniformAndShortWordRAM

/-!
# Counted-Loop Infrastructure and Fixed Uniform `O(n³)` Logarithmic-Word `StdInstr` Baseline

Provides reusable counted-loop execution helpers (`countedLoopStd`, `execStd_counted_loop`),
two's-complement signed arithmetic helpers (`bitvec_ofInt_sub`, `toInt_ofInt_of_two_mul_le`),
`Problem.SolvedInTimeLinearWordStd`, and the baseline fixed-program logarithmic-word solver
`uniformCubicMatMulProg` used as a non-vacuity witness in
`UnrestrictedWorkspaceAndGateElimination.lean`.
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


end TruthMines.BitLevelMatrixMultiplication

