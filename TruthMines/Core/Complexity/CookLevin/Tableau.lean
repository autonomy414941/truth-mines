module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import TruthMines.Core.Complexity.CookLevin.CNF
public import TruthMines.Core.Complexity.CookLevin.Classes
public import TruthMines.Core.Complexity.CookLevin.TM2Kit

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Micro-compiled `FinTM2` and Cook–Levin Computation Tableau

Compiles an arbitrary finite-stack `Turing.FinTM2` into single-stack-operation micro-instructions
and constructs the uniform template-based CNF tableau encoding accepting computations of length
at most `2 ^ B - 1` on inputs `(x, w)` with `w.length ≤ P`.

The template representation (`LitTmpl`, `ClauseTmpl`, `ProgTmpl`) is shared directly with
`CookLevinTM.lean` so the polynomial-time `FinTM2` emitter outputs `encodeCNF (tableauCNF ...)`
by definition without specification drift.
-/

@[expose] public section

namespace TruthMines.Core.Complexity.CookLevin

open Computability Turing TruthMines.Core.Complexity.FiniteStackTM2

/-! ### `encodeNat` / `decodeNat` bit-width helpers -/

/-- Any `n : ℕ` satisfies `n < 2 ^ (encodeNat n).length`. -/
lemma lt_two_pow_encodeNat_length (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases h0 : n = 0
      · subst h0; simp [encodeNat, encodeNum]
      · by_cases hb : n % 2 = 0
        · have heq : n = 2 * (n / 2) := by omega
          have hpos : n / 2 ≠ 0 := by omega
          have hmul : encodeNat n = false :: encodeNat (n / 2) := by
            conv_lhs => rw [heq]
            rw [encodeNat_mul_two, ite_eq_right_iff.mpr (fun h => absurd h hpos)]
          rw [hmul, List.length_cons, Nat.pow_succ]
          have := ih (n / 2) (by omega)
          omega
        · have heq : n = 2 * (n / 2) + 1 := by omega
          have hmul : encodeNat n = true :: encodeNat (n / 2) := by
            conv_lhs => rw [heq]
            exact encodeNat_mul_two_add_one (n / 2)
          rw [hmul, List.length_cons, Nat.pow_succ]
          have := ih (n / 2) (by omega)
          omega

/-- `decodeNat` is injective on bit lists ending with `true`. -/
lemma decodeNat_append_true_inj {xs ys : List Bool}
    (h : decodeNat (xs ++ [true]) = decodeNat (ys ++ [true])) : xs = ys := by
  have h1 := encodeNat_decodeNat_of_isCanon (isCanonBits_append_true xs)
  have h2 := encodeNat_decodeNat_of_isCanon (isCanonBits_append_true ys)
  rw [h] at h1
  exact List.append_cancel_right (h1.symm.trans h2)

/-- `encodeNat (decodeNat (bs ++ [true])) = bs ++ [true]`. -/
lemma encodeNat_decodeNat_append_true (bs : List Bool) :
    encodeNat (decodeNat (bs ++ [true])) = bs ++ [true] :=
  encodeNat_decodeNat_of_isCanon (isCanonBits_append_true bs)

/-- Upper bound `2 ^ (encodeNat n).length ≤ 2 * (n + 1)`. -/
lemma two_pow_encodeNat_length_le (n : ℕ) : 2 ^ (encodeNat n).length ≤ 2 * (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases h0 : n = 0
      · subst h0; simp [encodeNat, encodeNum]
      · by_cases h1 : n = 1
        · subst h1
          have : encodeNat 1 = [true] := encodeNat_mul_two_add_one 0
          simp [this]
        · by_cases hb : n % 2 = 0
          · have heq : n = 2 * (n / 2) := by omega
            have hpos : n / 2 ≠ 0 := by omega
            have hmul : encodeNat n = false :: encodeNat (n / 2) := by
              conv_lhs => rw [heq]
              rw [encodeNat_mul_two, ite_eq_right_iff.mpr (fun h => absurd h hpos)]
            rw [hmul, List.length_cons, Nat.pow_succ]
            have hih := ih (n / 2) (by omega)
            have hpow := Nat.mul_le_mul_right 2 (show 2 ^ (encodeNat (n / 2)).length ≤ 2 * (n / 2) by
              by_cases hn2 : n / 2 = 1
              · rw [hn2]
                have : encodeNat 1 = [true] := encodeNat_mul_two_add_one 0
                simp [this]
              · have := ih (n / 2) (by omega)
                exact by
                  clear this
                  have hsub : ∀ m, m ≥ 1 → 2 ^ (encodeNat m).length ≤ 2 * m := by
                    intro m
                    induction m using Nat.strongRecOn with
                    | ind m ihm =>
                        intro hm
                        by_cases hm1 : m = 1
                        · subst hm1
                          have : encodeNat 1 = [true] := encodeNat_mul_two_add_one 0
                          simp [this]
                        · by_cases hmb : m % 2 = 0
                          · have hmeq : m = 2 * (m / 2) := by omega
                            have hmm : encodeNat m = false :: encodeNat (m / 2) := by
                              conv_lhs => rw [hmeq]
                              rw [encodeNat_mul_two, ite_eq_right_iff.mpr (by omega)]
                            rw [hmm, List.length_cons, Nat.pow_succ]
                            have := ihm (m / 2) (by omega) (by omega)
                            omega
                          · have hmeq : m = 2 * (m / 2) + 1 := by omega
                            have hmm : encodeNat m = true :: encodeNat (m / 2) := by
                              conv_lhs => rw [hmeq]
                              exact encodeNat_mul_two_add_one (m / 2)
                            rw [hmm, List.length_cons, Nat.pow_succ]
                            have := ihm (m / 2) (by omega) (by omega)
                            omega
                  exact hsub (n / 2) (by omega))
            omega
          · have heq : n = 2 * (n / 2) + 1 := by omega
            have hmul : encodeNat n = true :: encodeNat (n / 2) := by
              conv_lhs => rw [heq]
              exact encodeNat_mul_two_add_one (n / 2)
            rw [hmul, List.length_cons, Nat.pow_succ]
            have hih := ih (n / 2) (by omega)
            omega

/-! ### Single-stack-operation micro-machine compiler for `Turing.FinTM2` -/

/-- A single-step micro-instruction performing at most one stack operation. -/
inductive MicroInstr (K : Type) (Γ : K → Type) (PC σ : Type) : Type
  | push (k : K) (f : σ → Γ k) (next : PC)
  | peek (k : K) (f : σ → Option (Γ k) → σ) (next : PC)
  | pop (k : K) (f : σ → Option (Γ k) → σ) (next : PC)
  | load (f : σ → σ) (next : PC)
  | branch (p : σ → Bool) (t e : PC)
  | goto (f : σ → PC)
  | halt

/-- Position inside a `Turing.TM2.Stmt` syntax tree. -/
inductive StmtLoc {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → Type
  | here {st} : StmtLoc st
  | pushD {k f q} : StmtLoc q → StmtLoc (.push k f q)
  | peekD {k f q} : StmtLoc q → StmtLoc (.peek k f q)
  | popD {k f q} : StmtLoc q → StmtLoc (.pop k f q)
  | loadD {f q} : StmtLoc q → StmtLoc (.load f q)
  | brL {p q₁ q₂} : StmtLoc q₁ → StmtLoc (.branch p q₁ q₂)
  | brR {p q₁ q₂} : StmtLoc q₂ → StmtLoc (.branch p q₁ q₂)

instance instDecidableEqStmtLoc {K : Type} {Γ : K → Type} {Λ σ : Type} :
    ∀ {st : Turing.TM2.Stmt Γ Λ σ}, DecidableEq (StmtLoc st)
  | _, .here, .here => isTrue rfl
  | .push _ _ _, .pushD a, .pushD b =>
      match instDecidableEqStmtLoc a b with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .peek _ _ _, .peekD a, .peekD b =>
      match instDecidableEqStmtLoc a b with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .pop _ _ _, .popD a, .popD b =>
      match instDecidableEqStmtLoc a b with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .load _ _, .loadD a, .loadD b =>
      match instDecidableEqStmtLoc a b with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .branch _ _ _, .brL a, .brL b =>
      match instDecidableEqStmtLoc a b with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .branch _ _ _, .brR a, .brR b =>
      match instDecidableEqStmtLoc a b with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | _, .here, .pushD _ | _, .here, .peekD _ | _, .here, .popD _ | _, .here, .loadD _
  | _, .here, .brL _ | _, .here, .brR _
  | _, .pushD _, .here | _, .peekD _, .here | _, .popD _, .here | _, .loadD _, .here
  | _, .brL _, .here | _, .brR _, .here
  | _, .brL _, .brR _ | _, .brR _, .brL _ => isFalse (by intro h; cases h)

/-- Enumeration of all positions inside a `Stmt`. -/
def stmtLocList {K : Type} {Γ : K → Type} {Λ σ : Type} :
    ∀ (st : Turing.TM2.Stmt Γ Λ σ), List (StmtLoc st)
  | .push _ _ q => .here :: (stmtLocList q).map .pushD
  | .peek _ _ q => .here :: (stmtLocList q).map .peekD
  | .pop _ _ q => .here :: (stmtLocList q).map .popD
  | .load _ q => .here :: (stmtLocList q).map .loadD
  | .branch _ q₁ q₂ => .here :: (stmtLocList q₁).map .brL ++ (stmtLocList q₂).map .brR
  | .goto _ => [.here]
  | .halt => [.here]

lemma mem_stmtLocList {K : Type} {Γ : K → Type} {Λ σ : Type} :
    ∀ {st : Turing.TM2.Stmt Γ Λ σ} (loc : StmtLoc st), loc ∈ stmtLocList st
  | .push _ _ _, .here => by simp [stmtLocList]
  | .peek _ _ _, .here => by simp [stmtLocList]
  | .pop _ _ _, .here => by simp [stmtLocList]
  | .load _ _, .here => by simp [stmtLocList]
  | .branch _ _ _, .here => by simp [stmtLocList]
  | .goto _, .here => by simp [stmtLocList]
  | .halt, .here => by simp [stmtLocList]
  | .push _ _ _, .pushD l => by simp [stmtLocList, mem_stmtLocList l]
  | .peek _ _ _, .peekD l => by simp [stmtLocList, mem_stmtLocList l]
  | .pop _ _ _, .popD l => by simp [stmtLocList, mem_stmtLocList l]
  | .load _ _, .loadD l => by simp [stmtLocList, mem_stmtLocList l]
  | .branch _ _ _, .brL l => by simp [stmtLocList, mem_stmtLocList l]
  | .branch _ _ _, .brR l => by simp [stmtLocList, mem_stmtLocList l]

noncomputable instance instFintypeStmtLoc {K : Type} {Γ : K → Type} {Λ σ : Type}
    (st : Turing.TM2.Stmt Γ Λ σ) : Fintype (StmtLoc st) :=
  ⟨(stmtLocList st).toFinset, fun l => List.mem_toFinset.mpr (mem_stmtLocList l)⟩

/-- Maximum number of micro-steps to execute a `Turing.TM2.Stmt`. -/
def stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtDepth q + 1
  | .peek _ _ q => stmtDepth q + 1
  | .pop _ _ q => stmtDepth q + 1
  | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .goto _ => 1
  | .halt => 1

/-- Program counter of the micro-compiled `FinTM2`. -/
abbrev MicroPC (tm : Turing.FinTM2) : Type :=
  Σ l : tm.Λ, StmtLoc (tm.m l)

/-- Entry micro-PC for a macro label `l`. -/
def microEntry (tm : Turing.FinTM2) (l : tm.Λ) : MicroPC tm :=
  ⟨l, .here⟩

/-- Compile a position inside `st` to a single `MicroInstr`. -/
def compileStmtLoc {K : Type} {Γ : K → Type} {Λ σ PC : Type}
    (entry : Λ → PC) :
    ∀ {st : Turing.TM2.Stmt Γ Λ σ} (_wrap : StmtLoc st → PC),
      StmtLoc st → MicroInstr K Γ PC σ
  | .push k f _, wrap, .here => .push k f (wrap (.pushD .here))
  | .peek k f _, wrap, .here => .peek k f (wrap (.peekD .here))
  | .pop k f _, wrap, .here => .pop k f (wrap (.popD .here))
  | .load f _, wrap, .here => .load f (wrap (.loadD .here))
  | .branch p _ _, wrap, .here => .branch p (wrap (.brL .here)) (wrap (.brR .here))
  | .goto f, _, .here => .goto (fun v => entry (f v))
  | .halt, _, .here => .halt
  | .push _ _ _, wrap, .pushD loc => compileStmtLoc entry (fun l => wrap (.pushD l)) loc
  | .peek _ _ _, wrap, .peekD loc => compileStmtLoc entry (fun l => wrap (.peekD l)) loc
  | .pop _ _ _, wrap, .popD loc => compileStmtLoc entry (fun l => wrap (.popD l)) loc
  | .load _ _, wrap, .loadD loc => compileStmtLoc entry (fun l => wrap (.loadD l)) loc
  | .branch _ _ _, wrap, .brL loc => compileStmtLoc entry (fun l => wrap (.brL l)) loc
  | .branch _ _ _, wrap, .brR loc => compileStmtLoc entry (fun l => wrap (.brR l)) loc

/-- Fetch the compiled micro-instruction at `pc`. -/
def compileInstr (tm : Turing.FinTM2) (pc : MicroPC tm) :
    MicroInstr tm.K tm.Γ (MicroPC tm) tm.σ :=
  compileStmtLoc (microEntry tm) (fun loc => ⟨pc.1, loc⟩) pc.2

/-- Upper bound on micro-steps per macro step of `tm`. -/
def tmMaxMicro (tm : Turing.FinTM2) : ℕ :=
  let : Fintype tm.Λ := tm.ΛFin
  1 + Finset.univ.sup (fun l : tm.Λ => stmtDepth (tm.m l))

lemma stmtDepth_le_tmMaxMicro (tm : Turing.FinTM2) (l : tm.Λ) :
    stmtDepth (tm.m l) ≤ tmMaxMicro tm := by
  let : Fintype tm.Λ := tm.ΛFin
  unfold tmMaxMicro
  have h := Finset.le_sup (f := fun l' : tm.Λ => stmtDepth (tm.m l')) (Finset.mem_univ l)
  exact Nat.le_trans h (Nat.le_add_left _ _)

lemma tmMaxMicro_pos (tm : Turing.FinTM2) : 1 ≤ tmMaxMicro tm := by
  unfold tmMaxMicro; exact Nat.le_add_right _ _

/-- Micro-machine configuration. -/
structure MicroCfg (tm : Turing.FinTM2) where
  pc : Option (MicroPC tm)
  var : tm.σ
  stk : ∀ k, List (tm.Γ k)

/-- Convert a macro `TM2.Cfg` to its entry `MicroCfg`. -/
def toMicroCfg (tm : Turing.FinTM2) (c : tm.Cfg) : MicroCfg tm :=
  ⟨c.l.map (microEntry tm), c.var, c.stk⟩

/-- Single-stack update operation induced by a micro-step. -/
inductive StackOp (α : Type) : Type
  | noop
  | push (a : α)
  | pop
  deriving DecidableEq

/-- Apply a `StackOp` to a stack (top of stack is list head). -/
def applyStackOp {α : Type} : StackOp α → List α → List α
  | .noop, s => s
  | .push a, s => a :: s
  | .pop, s => s.tail

/-- Full finite control state: optional micro-PC, TM2 state, and top symbol of every stack. -/
abbrev MicroCtrl (tm : Turing.FinTM2) : Type :=
  Option (MicroPC tm) × tm.σ × (∀ k, Option (tm.Γ k))

/-- Stack operation performed on stack `k` when control state is `c`. -/
def microStepOp (tm : Turing.FinTM2) (c : MicroCtrl tm) (k : tm.K) : StackOp (tm.Γ k) :=
  match c.1 with
  | none => .noop
  | some pc =>
      match compileInstr tm pc with
      | .push k' f _ =>
          if h : k' = k then .push (h ▸ f c.2.1) else .noop
      | .pop k' _ _ =>
          if k' = k then .pop else .noop
      | _ => .noop

/-- Next `(pc, var)` produced from control state `c` (halted states stutter). -/
def microNextPCState (tm : Turing.FinTM2) (c : MicroCtrl tm) : Option (MicroPC tm) × tm.σ :=
  match c.1 with
  | none => (none, c.2.1)
  | some pc =>
      match compileInstr tm pc with
      | .push _ _ next => (some next, c.2.1)
      | .peek k' f next => (some next, f c.2.1 (c.2.2 k'))
      | .pop k' f next => (some next, f c.2.1 (c.2.2 k'))
      | .load f next => (some next, f c.2.1)
      | .branch p t e => (some (if p c.2.1 then t else e), c.2.1)
      | .goto f => (some (f c.2.1), c.2.1)
      | .halt => (none, c.2.1)

/-- Deterministic single-step transition of the micro-machine (halted states stutter). -/
def microStep (tm : Turing.FinTM2) (cfg : MicroCfg tm) : MicroCfg tm :=
  let c : MicroCtrl tm := (cfg.pc, cfg.var, fun k => (cfg.stk k).head?)
  let nv := microNextPCState tm c
  ⟨nv.1, nv.2, fun k => applyStackOp (microStepOp tm c k) (cfg.stk k)⟩

@[simp]
lemma microStep_halted (tm : Turing.FinTM2) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    microStep tm ⟨none, v, S⟩ = ⟨none, v, S⟩ := rfl

lemma microStep_iter_halted (tm : Turing.FinTM2) (n : ℕ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    (microStep tm)^[n] ⟨none, v, S⟩ = ⟨none, v, S⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, microStep_halted, ih]

private lemma microStep_compileStmtLoc (tm : Turing.FinTM2) :
    ∀ {st : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ}
      (wrap : StmtLoc st → MicroPC tm)
      (_hwrap : ∀ loc, compileInstr tm (wrap loc) = compileStmtLoc (microEntry tm) wrap loc)
      (v : tm.σ) (S : ∀ k, List (tm.Γ k)),
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ stmtDepth st ∧
        (microStep tm)^[n] ⟨some (wrap .here), v, S⟩ =
          toMicroCfg tm (Turing.TM2.stepAux st v S) ∧
        ∀ i < n, ((microStep tm)^[i] ⟨some (wrap .here), v, S⟩).pc.isSome = true
  | .push k f q, wrap, hwrap, v, S => by
      have h1 : microStep tm ⟨some (wrap .here), v, S⟩ =
          ⟨some (wrap (.pushD .here)), v, Function.update S k (f v :: S k)⟩ := by
        simp only [microStep, microNextPCState, microStepOp, hwrap, compileStmtLoc]
        congr 1; funext k'
        by_cases hk : k = k'
        · subst hk; simp [applyStackOp]
        · simp [hk, Ne.symm hk, applyStackOp]
      rcases microStep_compileStmtLoc tm (fun l => wrap (.pushD l))
        (fun l => by simpa [compileStmtLoc] using hwrap (.pushD l))
        v (Function.update S k (f v :: S k)) with ⟨n, hn1, hnd, hend, hmid⟩
      refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, h1]; exact hend
      · intro i hi
        cases i with
        | zero => rfl
        | succ i => rw [Function.iterate_succ_apply, h1]; exact hmid i (by omega)
  | .peek k f q, wrap, hwrap, v, S => by
      have h1 : microStep tm ⟨some (wrap .here), v, S⟩ =
          ⟨some (wrap (.peekD .here)), f v (S k).head?, S⟩ := by
        simp only [microStep, microNextPCState, microStepOp, hwrap, compileStmtLoc, applyStackOp]
      rcases microStep_compileStmtLoc tm (fun l => wrap (.peekD l))
        (fun l => by simpa [compileStmtLoc] using hwrap (.peekD l))
        (f v (S k).head?) S with ⟨n, hn1, hnd, hend, hmid⟩
      refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, h1]; exact hend
      · intro i hi
        cases i with
        | zero => rfl
        | succ i => rw [Function.iterate_succ_apply, h1]; exact hmid i (by omega)
  | .pop k f q, wrap, hwrap, v, S => by
      have h1 : microStep tm ⟨some (wrap .here), v, S⟩ =
          ⟨some (wrap (.popD .here)), f v (S k).head?, Function.update S k (S k).tail⟩ := by
        simp only [microStep, microNextPCState, microStepOp, hwrap, compileStmtLoc]
        congr 1; funext k'
        by_cases hk : k = k'
        · subst hk; simp [applyStackOp]
        · simp [hk, Ne.symm hk, applyStackOp]
      rcases microStep_compileStmtLoc tm (fun l => wrap (.popD l))
        (fun l => by simpa [compileStmtLoc] using hwrap (.popD l))
        (f v (S k).head?) (Function.update S k (S k).tail) with ⟨n, hn1, hnd, hend, hmid⟩
      refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, h1]; exact hend
      · intro i hi
        cases i with
        | zero => rfl
        | succ i => rw [Function.iterate_succ_apply, h1]; exact hmid i (by omega)
  | .load f q, wrap, hwrap, v, S => by
      have h1 : microStep tm ⟨some (wrap .here), v, S⟩ =
          ⟨some (wrap (.loadD .here)), f v, S⟩ := by
        simp only [microStep, microNextPCState, microStepOp, hwrap, compileStmtLoc, applyStackOp]
      rcases microStep_compileStmtLoc tm (fun l => wrap (.loadD l))
        (fun l => by simpa [compileStmtLoc] using hwrap (.loadD l))
        (f v) S with ⟨n, hn1, hnd, hend, hmid⟩
      refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, h1]; exact hend
      · intro i hi
        cases i with
        | zero => rfl
        | succ i => rw [Function.iterate_succ_apply, h1]; exact hmid i (by omega)
  | .branch p q₁ q₂, wrap, hwrap, v, S => by
      cases hp : p v with
      | true =>
          have h1 : microStep tm ⟨some (wrap .here), v, S⟩ =
              ⟨some (wrap (.brL .here)), v, S⟩ := by
            simp only [microStep, microNextPCState, microStepOp, hwrap, compileStmtLoc, hp,
              ↓reduceIte, applyStackOp]
          rcases microStep_compileStmtLoc tm (fun l => wrap (.brL l))
            (fun l => by simpa [compileStmtLoc] using hwrap (.brL l)) v S
            with ⟨n, hn1, hnd, hend, hmid⟩
          refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_, ?_⟩
          · rw [Function.iterate_succ_apply, h1]
            simpa [Turing.TM2.stepAux, hp] using hend
          · intro i hi
            cases i with
            | zero => rfl
            | succ i => rw [Function.iterate_succ_apply, h1]; exact hmid i (by omega)
      | false =>
          have h1 : microStep tm ⟨some (wrap .here), v, S⟩ =
              ⟨some (wrap (.brR .here)), v, S⟩ := by
            simp only [microStep, microNextPCState, microStepOp, hwrap, compileStmtLoc, hp,
              Bool.false_eq_true, ↓reduceIte, applyStackOp]
          rcases microStep_compileStmtLoc tm (fun l => wrap (.brR l))
            (fun l => by simpa [compileStmtLoc] using hwrap (.brR l)) v S
            with ⟨n, hn1, hnd, hend, hmid⟩
          refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_, ?_⟩
          · rw [Function.iterate_succ_apply, h1]
            simpa [Turing.TM2.stepAux, hp] using hend
          · intro i hi
            cases i with
            | zero => rfl
            | succ i => rw [Function.iterate_succ_apply, h1]; exact hmid i (by omega)
  | .goto f, wrap, hwrap, v, S => by
      refine ⟨1, le_rfl, by simp [stmtDepth], ?_, ?_⟩
      · simp [microStep, microNextPCState, microStepOp, hwrap, compileStmtLoc, applyStackOp,
          toMicroCfg, Turing.TM2.stepAux, microEntry]
      · intro i hi; cases i with | zero => rfl | succ i => omega
  | .halt, wrap, hwrap, v, S => by
      refine ⟨1, le_rfl, by simp [stmtDepth], ?_, ?_⟩
      · simp [microStep, microNextPCState, microStepOp, hwrap, compileStmtLoc, applyStackOp,
          toMicroCfg, Turing.TM2.stepAux]
      · intro i hi; cases i with | zero => rfl | succ i => omega

/-- Each macro step from label `l` compiles to `k ∈ [1, tmMaxMicro tm]` micro-steps with no
premature halt. -/
lemma microStep_simulates_macro (tm : Turing.FinTM2) (l : tm.Λ) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ tmMaxMicro tm ∧
      (microStep tm)^[n] ⟨some (microEntry tm l), v, S⟩ =
        toMicroCfg tm (Turing.TM2.stepAux (tm.m l) v S) ∧
      ∀ i < n, ((microStep tm)^[i] ⟨some (microEntry tm l), v, S⟩).pc.isSome = true := by
  rcases microStep_compileStmtLoc tm (fun loc => ⟨l, loc⟩) (fun _ => rfl) v S
    with ⟨n, hn1, hnd, hend, hmid⟩
  exact ⟨n, hn1, hnd.trans (stmtDepth_le_tmMaxMicro tm l), hend, hmid⟩

/-- Completeness of micro-compilation: a halting macro computation in `t` steps reaches the
same halted configuration in `microStep` at every time `T ≥ t * tmMaxMicro tm`. -/
theorem compileTM_complete (tm : Turing.FinTM2) {t T : ℕ} {c : tm.Cfg}
    {v : tm.σ} {S : ∀ k, List (tm.Γ k)}
    (hrun : (flip bind tm.step)^[t] (some c) = some ⟨none, v, S⟩)
    (hT : t * tmMaxMicro tm ≤ T) :
    (microStep tm)^[T] (toMicroCfg tm c) = ⟨none, v, S⟩ := by
  induction t generalizing c T with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at hrun
      cases hrun
      exact microStep_iter_halted tm T v S
  | succ t ih =>
      rw [Function.iterate_succ_apply] at hrun; dsimp only [flip, Option.bind] at hrun
      rcases c with ⟨ol, cv, cS⟩
      cases ol with
      | none =>
          change (flip bind tm.step)^[t] none = some ⟨none, v, S⟩ at hrun
          rw [iterate_flip_bind_none] at hrun
          cases hrun
      | some l =>
          rcases microStep_simulates_macro tm l cv cS with ⟨k, _, hkle, hkeq, _⟩
          have hTge : k ≤ T := by
            rw [Nat.succ_mul] at hT; omega
          have hsub : t * tmMaxMicro tm ≤ T - k := by
            rw [Nat.succ_mul] at hT; omega
          have hsplit : T = (T - k) + k := by omega
          rw [hsplit, Function.iterate_add_apply]
          change (microStep tm)^[T - k] ((microStep tm)^[k] ⟨some (microEntry tm l), cv, cS⟩) = _
          rw [hkeq]
          exact ih hrun hsub

/-- Soundness of micro-compilation: if `microStep` reaches a halted configuration from a macro
configuration in `T` micro-steps, then `tm.step` reaches the exact same halted configuration. -/
theorem compileTM_sound (tm : Turing.FinTM2) :
    ∀ (T : ℕ) (c : tm.Cfg) (v : tm.σ) (S : ∀ k, List (tm.Γ k)),
      (microStep tm)^[T] (toMicroCfg tm c) = ⟨none, v, S⟩ →
      ∃ t : ℕ, t ≤ T ∧ (flip bind tm.step)^[t] (some c) = some ⟨none, v, S⟩ := by
  intro T
  induction T using Nat.strongRecOn with
  | ind T ih =>
      intro c v S hrun
      rcases c with ⟨ol, cv, cS⟩
      cases ol with
      | none =>
          simp only [toMicroCfg, Option.map_none, microStep_iter_halted, MicroCfg.mk.injEq,
            true_and] at hrun
          rcases hrun with ⟨rfl, rfl⟩
          exact ⟨0, Nat.zero_le _, rfl⟩
      | some l =>
          rcases microStep_simulates_macro tm l cv cS with ⟨k, hk1, _, hkeq, hmid⟩
          have hkT : k ≤ T := by
            by_contra hlt
            push Not at hlt
            have hsome := hmid T hlt
            have := congrArg MicroCfg.pc hrun
            dsimp only [toMicroCfg, Option.map_some] at this
            rw [this] at hsome
            simp at hsome
          have hsplit : T = (T - k) + k := by omega
          rw [hsplit, Function.iterate_add_apply] at hrun
          change (microStep tm)^[T - k] ((microStep tm)^[k] ⟨some (microEntry tm l), cv, cS⟩) = _ at hrun
          rw [hkeq] at hrun
          rcases ih (T - k) (by omega) (Turing.TM2.stepAux (tm.m l) cv cS) v S hrun
            with ⟨t, ht, htrun⟩
          refine ⟨t + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply]; dsimp only [flip, Option.bind]
          exact htrun

/-! ### Shared clause/literal templates for `Tableau.lean` and `CookLevinTM.lean` -/

/-- Selector for the time-index bit field in a tableau variable template. -/
inductive TimeSel : Type
  | zero | last | t | t1
  deriving DecidableEq

/-- Selector for the stack-position bit field in a tableau variable template. -/
inductive PosSel : Type
  | none | zero | one | j | j1
  deriving DecidableEq

/-- Template for a single CNF literal whose variable index is assembled from a fixed tag,
a time field, an optional stack-position field, and a trailing `true` sentinel bit. -/
structure LitTmpl where
  tag : List Bool
  time : TimeSel
  pos : PosSel
  pol : Bool
  deriving DecidableEq

abbrev ClauseTmpl := List LitTmpl
abbrev ProgTmpl := List ClauseTmpl

/-- Concrete `B`-bit time vector selected by `TimeSel`. -/
def selTimeBits (B : ℕ) (tBits t1Bits : List Bool) : TimeSel → List Bool
  | .zero => List.replicate B false
  | .last => List.replicate B true
  | .t => tBits
  | .t1 => t1Bits

/-- Concrete stack-position vector selected by `PosSel`. -/
def selPosBits (B : ℕ) (jBits j1Bits : List Bool) : PosSel → List Bool
  | .none => []
  | .zero => List.replicate B false
  | .one => true :: List.replicate (B - 1) false
  | .j => jBits
  | .j1 => j1Bits

lemma selTimeBits_length {B : ℕ} {tBits t1Bits : List Bool}
    (ht : tBits.length = B) (ht1 : t1Bits.length = B) (s : TimeSel) :
    (selTimeBits B tBits t1Bits s).length = B := by
  cases s <;> simp [selTimeBits, ht, ht1]

lemma selPosBits_length {B : ℕ} (hB : 1 ≤ B) {jBits j1Bits : List Bool}
    (hj : jBits.length = B) (hj1 : j1Bits.length = B) (s : PosSel) :
    (selPosBits B jBits j1Bits s).length = if s = .none then 0 else B := by
  cases s <;> simp [selPosBits, hj, hj1]; omega

/-- Variable ID bit list produced by a literal template (before trailing `true` sentinel). -/
def litTmplRawBits (B : ℕ) (tBits t1Bits jBits j1Bits : List Bool) (lt : LitTmpl) : List Bool :=
  lt.tag ++ selTimeBits B tBits t1Bits lt.time ++ selPosBits B jBits j1Bits lt.pos

/-- Instantiate a literal template at concrete bit vectors `(tBits, t1Bits, jBits, j1Bits)`. -/
def evalLitTmpl (B : ℕ) (tBits t1Bits jBits j1Bits : List Bool) (lt : LitTmpl) : Lit :=
  ⟨decodeNat (litTmplRawBits B tBits t1Bits jBits j1Bits lt ++ [true]), lt.pol⟩

/-- Instantiate a clause template. -/
def evalClauseTmpl (B : ℕ) (tBits t1Bits jBits j1Bits : List Bool) (ct : ClauseTmpl) : Clause :=
  ct.map (evalLitTmpl B tBits t1Bits jBits j1Bits)

/-- Instantiate a list of clause templates. -/
def evalProgTmpl (B : ℕ) (tBits t1Bits jBits j1Bits : List Bool) (pt : ProgTmpl) : CNF :=
  pt.map (evalClauseTmpl B tBits t1Bits jBits j1Bits)

/-- Bit encoding of an instantiated literal matches its template bit sequence directly. -/
lemma encodeLit_evalLitTmpl (B : ℕ) (tBits t1Bits jBits j1Bits : List Bool) (lt : LitTmpl) :
    encodeLit (evalLitTmpl B tBits t1Bits jBits j1Bits lt) =
      (litTmplRawBits B tBits t1Bits jBits j1Bits lt).map (fun b => if b then .bit1 else .bit0) ++
        [.bit1, if lt.pol then .litPos else .litNeg] := by
  simp only [encodeLit, evalLitTmpl, litTmplRawBits,
    encodeNat_decodeNat_append_true, List.map_append]
  cases lt with
  | mk tag time pos pol => cases pol <;> simp [List.append_assoc]

/-! ### Tableau specification for a finite-stack verifier `FinTM2` -/

/-- Bundled finite-stack verifier with finite alphabets on every stack and binary I/O
equivalences `e₀ : Γ k₀ ≃ Bool ⊕ Bool` and `e₁ : Γ k₁ ≃ Bool`. -/
structure TableauSpec where
  tm : Turing.FinTM2
  stkFin : ∀ k, Fintype (tm.Γ k)
  e₀ : tm.Γ tm.k₀ ≃ Bool ⊕ Bool
  e₁ : tm.Γ tm.k₁ ≃ Bool

namespace TableauSpec

open scoped Classical

variable (spec : TableauSpec)

/-- Finite enumeration of all stack identifiers. -/
noncomputable def ksEnum : List spec.tm.K :=
  let : Fintype spec.tm.K := spec.tm.kFin
  Finset.univ.toList

lemma mem_ksEnum (k : spec.tm.K) : k ∈ spec.ksEnum := by
  let : Fintype spec.tm.K := spec.tm.kFin
  exact Finset.mem_toList.mpr (Finset.mem_univ k)

/-- Finite enumeration of all `Option (Γ k)` cell values for stack `k`. -/
noncomputable def cellVals (k : spec.tm.K) : List (Option (spec.tm.Γ k)) :=
  let : Fintype (spec.tm.Γ k) := spec.stkFin k
  Finset.univ.toList

lemma mem_cellVals (k : spec.tm.K) (a : Option (spec.tm.Γ k)) : a ∈ spec.cellVals k := by
  let : Fintype (spec.tm.Γ k) := spec.stkFin k
  exact Finset.mem_toList.mpr (Finset.mem_univ a)

/-- Finite enumeration of all `MicroCtrl` states. -/
noncomputable def ctrlEnum : List (MicroCtrl spec.tm) :=
  let : Fintype spec.tm.K := spec.tm.kFin
  let : Fintype spec.tm.Λ := spec.tm.ΛFin
  let : Fintype spec.tm.σ := spec.tm.σFin
  let : ∀ k, Fintype (spec.tm.Γ k) := spec.stkFin
  Finset.univ.toList

lemma mem_ctrlEnum (c : MicroCtrl spec.tm) : c ∈ spec.ctrlEnum := by
  let : Fintype spec.tm.K := spec.tm.kFin
  let : Fintype spec.tm.Λ := spec.tm.ΛFin
  let : Fintype spec.tm.σ := spec.tm.σFin
  let : ∀ k, Fintype (spec.tm.Γ k) := spec.stkFin
  exact Finset.mem_toList.mpr (Finset.mem_univ c)

/-- Finite enumeration of all `(stack, cell value)` pairs. -/
noncomputable def cellEnum : List (Σ k : spec.tm.K, Option (spec.tm.Γ k)) :=
  let : Fintype spec.tm.K := spec.tm.kFin
  let : ∀ k, Fintype (spec.tm.Γ k) := spec.stkFin
  Finset.univ.toList

lemma mem_cellEnum (p : Σ k : spec.tm.K, Option (spec.tm.Γ k)) : p ∈ spec.cellEnum := by
  let : Fintype spec.tm.K := spec.tm.kFin
  let : ∀ k, Fintype (spec.tm.Γ k) := spec.stkFin
  exact Finset.mem_toList.mpr (Finset.mem_univ p)

/-- Fixed bit-width for control/cell tags. -/
noncomputable def tagW : ℕ :=
  (encodeNat (max spec.ctrlEnum.length spec.cellEnum.length)).length

/-- Injective index of a control state into `Fin (2 ^ tagW)`. -/
noncomputable def ctrlIdx (c : MicroCtrl spec.tm) : ℕ :=
  spec.ctrlEnum.idxOf c

/-- Injective index of a `(stack, cell value)` pair into `Fin (2 ^ tagW)`. -/
noncomputable def cellIdx (k : spec.tm.K) (a : Option (spec.tm.Γ k)) : ℕ :=
  spec.cellEnum.idxOf ⟨k, a⟩

lemma ctrlIdx_lt (c : MicroCtrl spec.tm) : spec.ctrlIdx c < 2 ^ spec.tagW := by
  have h1 : spec.ctrlIdx c < spec.ctrlEnum.length := List.idxOf_lt_length_of_mem (spec.mem_ctrlEnum c)
  have h2 := lt_two_pow_encodeNat_length (max spec.ctrlEnum.length spec.cellEnum.length)
  unfold tagW; omega

lemma cellIdx_lt (k : spec.tm.K) (a : Option (spec.tm.Γ k)) : spec.cellIdx k a < 2 ^ spec.tagW := by
  have h1 : spec.cellIdx k a < spec.cellEnum.length :=
    List.idxOf_lt_length_of_mem (spec.mem_cellEnum ⟨k, a⟩)
  have h2 := lt_two_pow_encodeNat_length (max spec.ctrlEnum.length spec.cellEnum.length)
  unfold tagW; omega

lemma ctrlIdx_inj {c₁ c₂ : MicroCtrl spec.tm} (h : spec.ctrlIdx c₁ = spec.ctrlIdx c₂) :
    c₁ = c₂ := by
  have h1 : spec.ctrlIdx c₁ < spec.ctrlEnum.length := List.idxOf_lt_length_of_mem (spec.mem_ctrlEnum c₁)
  have h2 : spec.ctrlIdx c₂ < spec.ctrlEnum.length := List.idxOf_lt_length_of_mem (spec.mem_ctrlEnum c₂)
  have e1 : spec.ctrlEnum[spec.ctrlIdx c₁] = c₁ := List.getElem_idxOf h1
  have e2 : spec.ctrlEnum[spec.ctrlIdx c₂] = c₂ := List.getElem_idxOf h2
  rw [← e1, ← e2]; simp only [h]

lemma cellIdx_inj {k₁ k₂ : spec.tm.K} {a₁ : Option (spec.tm.Γ k₁)} {a₂ : Option (spec.tm.Γ k₂)}
    (h : spec.cellIdx k₁ a₁ = spec.cellIdx k₂ a₂) :
    (⟨k₁, a₁⟩ : Σ k, Option (spec.tm.Γ k)) = ⟨k₂, a₂⟩ := by
  have h1 : spec.cellIdx k₁ a₁ < spec.cellEnum.length := List.idxOf_lt_length_of_mem (spec.mem_cellEnum ⟨k₁, a₁⟩)
  have h2 : spec.cellIdx k₂ a₂ < spec.cellEnum.length := List.idxOf_lt_length_of_mem (spec.mem_cellEnum ⟨k₂, a₂⟩)
  have e1 : spec.cellEnum[spec.cellIdx k₁ a₁] = ⟨k₁, a₁⟩ := List.getElem_idxOf h1
  have e2 : spec.cellEnum[spec.cellIdx k₂ a₂] = ⟨k₂, a₂⟩ := List.getElem_idxOf h2
  rw [← e1, ← e2]; simp only [h]

/-- Fixed-length (`tagW + 1`) tag for control variable `c` (leading bit `false`). -/
noncomputable def ctrlTag (c : MicroCtrl spec.tm) : List Bool :=
  false :: natToBitsLSB spec.tagW (spec.ctrlIdx c)

/-- Fixed-length (`tagW + 1`) tag for cell variable `(k, a)` (leading bit `true`). -/
noncomputable def cellTag (k : spec.tm.K) (a : Option (spec.tm.Γ k)) : List Bool :=
  true :: natToBitsLSB spec.tagW (spec.cellIdx k a)

/-- Variable index for control state `c` at time `t`. -/
noncomputable def ctrlVar (B : ℕ) (c : MicroCtrl spec.tm) (t : ℕ) : ℕ :=
  decodeNat (spec.ctrlTag c ++ natToBitsLSB B t ++ [true])

/-- Variable index for cell `(k, a)` at position `j` and time `t`. -/
noncomputable def cellVar (B : ℕ) (k : spec.tm.K) (a : Option (spec.tm.Γ k)) (j t : ℕ) : ℕ :=
  decodeNat (spec.cellTag k a ++ natToBitsLSB B t ++ natToBitsLSB B j ++ [true])

lemma ctrlVar_inj {B : ℕ} {c₁ c₂ : MicroCtrl spec.tm} {t₁ t₂ : ℕ}
    (ht₁ : t₁ < 2 ^ B) (ht₂ : t₂ < 2 ^ B)
    (h : spec.ctrlVar B c₁ t₁ = spec.ctrlVar B c₂ t₂) :
    c₁ = c₂ ∧ t₁ = t₂ := by
  have hbits := decodeNat_append_true_inj h
  have hlen : (spec.ctrlTag c₁).length = (spec.ctrlTag c₂).length := by simp [ctrlTag]
  have ⟨htag, htb⟩ := List.append_inj hbits hlen
  simp only [ctrlTag, List.cons.injEq, true_and] at htag
  have hc_bits := congrArg bitsToNatLSB htag
  rw [bitsToNatLSB_natToBitsLSB (spec.ctrlIdx_lt c₁),
    bitsToNatLSB_natToBitsLSB (spec.ctrlIdx_lt c₂)] at hc_bits
  have ht_bits := congrArg bitsToNatLSB htb
  rw [bitsToNatLSB_natToBitsLSB ht₁, bitsToNatLSB_natToBitsLSB ht₂] at ht_bits
  exact ⟨spec.ctrlIdx_inj hc_bits, ht_bits⟩

lemma cellVar_inj {B : ℕ} {k₁ k₂ : spec.tm.K} {a₁ : Option (spec.tm.Γ k₁)}
    {a₂ : Option (spec.tm.Γ k₂)} {j₁ j₂ t₁ t₂ : ℕ}
    (hj₁ : j₁ < 2 ^ B) (hj₂ : j₂ < 2 ^ B) (ht₁ : t₁ < 2 ^ B) (ht₂ : t₂ < 2 ^ B)
    (h : spec.cellVar B k₁ a₁ j₁ t₁ = spec.cellVar B k₂ a₂ j₂ t₂) :
    (⟨k₁, a₁⟩ : Σ k, Option (spec.tm.Γ k)) = ⟨k₂, a₂⟩ ∧ j₁ = j₂ ∧ t₁ = t₂ := by
  have hbits := decodeNat_append_true_inj h
  have hlen1 : (spec.cellTag k₁ a₁ ++ natToBitsLSB B t₁).length =
      (spec.cellTag k₂ a₂ ++ natToBitsLSB B t₂).length := by simp [cellTag]
  have ⟨htag_t, hjb⟩ := List.append_inj hbits hlen1
  have hlen2 : (spec.cellTag k₁ a₁).length = (spec.cellTag k₂ a₂).length := by simp [cellTag]
  have ⟨htag, htb⟩ := List.append_inj htag_t hlen2
  simp only [cellTag, List.cons.injEq, true_and] at htag
  have hc_bits := congrArg bitsToNatLSB htag
  rw [bitsToNatLSB_natToBitsLSB (spec.cellIdx_lt k₁ a₁),
    bitsToNatLSB_natToBitsLSB (spec.cellIdx_lt k₂ a₂)] at hc_bits
  have ht_bits := congrArg bitsToNatLSB htb
  rw [bitsToNatLSB_natToBitsLSB ht₁, bitsToNatLSB_natToBitsLSB ht₂] at ht_bits
  have hj_bits := congrArg bitsToNatLSB hjb
  rw [bitsToNatLSB_natToBitsLSB hj₁, bitsToNatLSB_natToBitsLSB hj₂] at hj_bits
  exact ⟨spec.cellIdx_inj hc_bits, hj_bits, ht_bits⟩

lemma ctrlVar_ne_cellVar {B : ℕ} (c : MicroCtrl spec.tm) (k : spec.tm.K)
    (a : Option (spec.tm.Γ k)) (j t₁ t₂ : ℕ) :
    spec.ctrlVar B c t₁ ≠ spec.cellVar B k a j t₂ := by
  intro h
  have hbits := decodeNat_append_true_inj h
  simp [ctrlTag, cellTag] at hbits

/-- Literal template builders. -/
noncomputable def ctrlLitT (c : MicroCtrl spec.tm) (ts : TimeSel) (pol : Bool) : LitTmpl :=
  ⟨spec.ctrlTag c, ts, .none, pol⟩

noncomputable def cellLitT (k : spec.tm.K) (a : Option (spec.tm.Γ k))
    (ts : TimeSel) (ps : PosSel) (pol : Bool) : LitTmpl :=
  ⟨spec.cellTag k a, ts, ps, pol⟩

/-! ### Fixed clause templates for the 5 tableau phases -/

/-- Phase 0a: initial control state at `t = 0`. -/
noncomputable def initCtrlTmpl : ProgTmpl :=
  [spec.ctrlEnum.filter (fun c =>
      decide (c.1 = some (microEntry spec.tm spec.tm.main)) &&
      decide (c.2.1 = spec.tm.initialState))
    |>.map (fun c => spec.ctrlLitT c .zero true)]

/-- Phase 0b: accepting halted configuration with output `[true]` at `t = 2^B - 1`. -/
noncomputable def acceptTmpl : ProgTmpl :=
  [spec.ctrlEnum.filter (fun c => c.1.isNone)
      |>.map (fun c => spec.ctrlLitT c .last true),
   [spec.cellLitT spec.tm.k₁ (some (spec.e₁.symm true)) .last .zero true],
   [spec.cellLitT spec.tm.k₁ none .last .one true]]

/-- Phase 1a: input bit `b` at position `j` of stack `k₀` (and `none` on all other stacks). -/
noncomputable def initXBitTmpl (b : Bool) : ProgTmpl :=
  [spec.cellLitT spec.tm.k₀ (some (spec.e₀.symm (.inl b))) .zero .j true] ::
    (spec.ksEnum.filter (fun k => decide (k ≠ spec.tm.k₀))).map (fun k =>
      [spec.cellLitT k none .zero .j true])

/-- Phase 1b: witness slot `j` of stack `k₀` (either `.inr false`, `.inr true`, or `none`,
with `none` monotone from `j` to `j + 1`), and `none` on all other stacks. -/
noncomputable def initPMarkTmpl : ProgTmpl :=
  [spec.cellLitT spec.tm.k₀ (some (spec.e₀.symm (.inr false))) .zero .j true,
   spec.cellLitT spec.tm.k₀ (some (spec.e₀.symm (.inr true))) .zero .j true,
   spec.cellLitT spec.tm.k₀ none .zero .j true] ::
  [spec.cellLitT spec.tm.k₀ none .zero .j false,
   spec.cellLitT spec.tm.k₀ none .zero .j1 true] ::
    (spec.ksEnum.filter (fun k => decide (k ≠ spec.tm.k₀))).map (fun k =>
      [spec.cellLitT k none .zero .j true])

/-- Phase 1c: empty tail slot `j` on every stack at `t = 0`. -/
noncomputable def initTailTmpl : ProgTmpl :=
  spec.ksEnum.map (fun k => [spec.cellLitT k none .zero .j true])

/-- Phase 2a: exactly one control state holds at time `t`, and its recorded stack tops match
position `0` of every stack at time `t`. -/
noncomputable def ctrlUniqTmpl : ProgTmpl :=
  (spec.ctrlEnum.map (fun c => spec.ctrlLitT c .t true)) ::
  (spec.ctrlEnum.flatMap (fun c₁ =>
    (spec.ctrlEnum.filter (fun c₂ => decide (c₁ ≠ c₂))).map (fun c₂ =>
      [spec.ctrlLitT c₁ .t false, spec.ctrlLitT c₂ .t false]))) ++
  (spec.ctrlEnum.flatMap (fun c =>
    spec.ksEnum.map (fun k =>
      [spec.ctrlLitT c .t false, spec.cellLitT k (c.2.2 k) .t .zero true])))

/-- Phase 2b: control transition consistency from `t` to `t1 = t + 1`. -/
noncomputable def ctrlTransTmpl : ProgTmpl :=
  spec.ctrlEnum.flatMap (fun c₁ =>
    (spec.ctrlEnum.filter (fun c₂ =>
      decide ((c₂.1, c₂.2.1) ≠ microNextPCState spec.tm c₁))).map (fun c₂ =>
        [spec.ctrlLitT c₁ .t false, spec.ctrlLitT c₂ .t1 false]))

/-- Phase 3: each cell `(k, j, t)` holds exactly one value in `Option (Γ k)`. -/
noncomputable def cellUniqTmpl : ProgTmpl :=
  spec.ksEnum.flatMap (fun k =>
    let vals := spec.cellVals k
    (vals.map (fun a => spec.cellLitT k a .t .j true)) ::
    (vals.flatMap (fun a₁ =>
      (vals.filter (fun a₂ => decide (a₁ ≠ a₂))).map (fun a₂ =>
        [spec.cellLitT k a₁ .t .j false, spec.cellLitT k a₂ .t .j false]))))

/-- Phase 4a: stack top update at `j = 0` for `push` operations. -/
noncomputable def stackZeroTmpl : ProgTmpl :=
  spec.ctrlEnum.flatMap (fun c =>
    spec.ksEnum.flatMap (fun k =>
      match microStepOp spec.tm c k with
      | .push b => [[spec.ctrlLitT c .t false, spec.cellLitT k (some b) .t1 .zero true]]
      | _ => []))

/-- Phase 4b: adjacent stack transition between `j` and `j1 = j + 1`. -/
noncomputable def stackStepTmpl : ProgTmpl :=
  spec.ctrlEnum.flatMap (fun c =>
    spec.ksEnum.flatMap (fun k =>
      match microStepOp spec.tm c k with
      | .noop =>
          (spec.cellVals k).map (fun a =>
            [spec.ctrlLitT c .t false, spec.cellLitT k a .t .j false, spec.cellLitT k a .t1 .j true])
      | .push _ =>
          (spec.cellVals k).map (fun a =>
            [spec.ctrlLitT c .t false, spec.cellLitT k a .t .j false, spec.cellLitT k a .t1 .j1 true])
      | .pop =>
          (spec.cellVals k).map (fun a =>
            [spec.ctrlLitT c .t false, spec.cellLitT k a .t .j1 false, spec.cellLitT k a .t1 .j true])))

/-- Phase 4c: top-index boundary at `j = 2^B - 1` (forbids overflow on `push`, copies on `noop`,
fills `none` on `pop`). -/
noncomputable def stackLastTmpl : ProgTmpl :=
  spec.ctrlEnum.flatMap (fun c =>
    spec.ksEnum.flatMap (fun k =>
      match microStepOp spec.tm c k with
      | .noop =>
          (spec.cellVals k).map (fun a =>
            [spec.ctrlLitT c .t false, spec.cellLitT k a .t .j false, spec.cellLitT k a .t1 .j true])
      | .push _ =>
          [[spec.ctrlLitT c .t false, spec.cellLitT k none .t .j true]]
      | .pop =>
          [[spec.ctrlLitT c .t false, spec.cellLitT k none .t1 .j true]]))

/-- Pure formula assembled by the exact 5-phase schedule of `CookLevinTM.lean`. -/
noncomputable def tableauCNF (B P : ℕ) (x : List Bool) : CNF :=
  let zB := List.replicate B false
  let bits := natToBitsLSB B
  let p0 := evalProgTmpl B zB zB zB zB (spec.initCtrlTmpl ++ spec.acceptTmpl)
  let p1a := (x.zipIdx).flatMap (fun (b, i) =>
    evalProgTmpl B zB zB (bits i) (bits (i + 1)) (spec.initXBitTmpl b))
  let p1b := (List.range P).flatMap (fun r =>
    evalProgTmpl B zB zB (bits (x.length + r)) (bits (x.length + r + 1)) spec.initPMarkTmpl)
  let p1c := (List.range (2 ^ B - (x.length + P))).flatMap (fun r =>
    evalProgTmpl B zB zB (bits (x.length + P + r)) zB spec.initTailTmpl)
  let p2 := (List.range (2 ^ B)).flatMap (fun t =>
    evalProgTmpl B (bits t) zB zB zB spec.ctrlUniqTmpl ++
    if t + 1 < 2 ^ B then evalProgTmpl B (bits t) (bits (t + 1)) zB zB spec.ctrlTransTmpl else [])
  let p3 := (List.range (2 ^ B)).flatMap (fun t =>
    (List.range (2 ^ B)).flatMap (fun j =>
      evalProgTmpl B (bits t) zB (bits j) zB spec.cellUniqTmpl))
  let p4 := (List.range (2 ^ B - 1)).flatMap (fun t =>
    evalProgTmpl B (bits t) (bits (t + 1)) zB zB spec.stackZeroTmpl ++
    (List.range (2 ^ B - 1)).flatMap (fun j =>
      evalProgTmpl B (bits t) (bits (t + 1)) (bits j) (bits (j + 1)) spec.stackStepTmpl) ++
    evalProgTmpl B (bits t) (bits (t + 1)) (bits (2 ^ B - 1)) zB spec.stackLastTmpl)
  p0 ++ p1a ++ p1b ++ p1c ++ p2 ++ p3 ++ p4

/-! ### Tableau completeness and soundness -/

private lemma eval_ctrlLitT {B : ℕ} {α : ℕ → Bool} {tBits t1Bits jBits j1Bits : List Bool}
    {t t1 : ℕ} (ht : tBits = natToBitsLSB B t) (ht1 : t1Bits = natToBitsLSB B t1)
    (c : MicroCtrl spec.tm) (ts : TimeSel) (pol : Bool) :
    (evalLitTmpl B tBits t1Bits jBits j1Bits (spec.ctrlLitT c ts pol)).eval α =
      (α (spec.ctrlVar B c (match ts with
        | .zero => 0 | .last => 2 ^ B - 1 | .t => t | .t1 => t1)) == pol) := by
  have hzero : List.replicate B false = natToBitsLSB B 0 := by
    have : ∀ n, List.replicate n false = natToBitsLSB n 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, natToBitsLSB, ih]
    exact this B
  have hlast : List.replicate B true = natToBitsLSB B (2 ^ B - 1) := by
    have : ∀ n, List.replicate n true = natToBitsLSB n (2 ^ n - 1) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          have hodd : (2 ^ (n + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
          have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by rw [Nat.pow_succ]; omega
          simp [List.replicate_succ, natToBitsLSB, hodd, hdiv, ih]
    exact this B
  cases ts <;> cases pol <;>
    simp [evalLitTmpl, litTmplRawBits, ctrlLitT, selTimeBits, selPosBits, ctrlVar,
      ht, ht1, hzero, hlast, Lit.eval]

private lemma eval_cellLitT {B : ℕ} (hB : 1 ≤ B) {α : ℕ → Bool}
    {tBits t1Bits jBits j1Bits : List Bool} {t t1 j j1 : ℕ}
    (ht : tBits = natToBitsLSB B t) (ht1 : t1Bits = natToBitsLSB B t1)
    (hj : jBits = natToBitsLSB B j) (hj1 : j1Bits = natToBitsLSB B j1)
    (k : spec.tm.K) (a : Option (spec.tm.Γ k)) (ts : TimeSel) (ps : PosSel) (pol : Bool)
    (hps : ps ≠ .none) :
    (evalLitTmpl B tBits t1Bits jBits j1Bits (spec.cellLitT k a ts ps pol)).eval α =
      (α (spec.cellVar B k a (match ps with
        | .none => 0 | .zero => 0 | .one => 1 | .j => j | .j1 => j1)
        (match ts with
        | .zero => 0 | .last => 2 ^ B - 1 | .t => t | .t1 => t1)) == pol) := by
  have hzero : List.replicate B false = natToBitsLSB B 0 := by
    have : ∀ n, List.replicate n false = natToBitsLSB n 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, natToBitsLSB, ih]
    exact this B
  have hone : true :: List.replicate (B - 1) false = natToBitsLSB B 1 := by
    cases B with
    | zero => omega
    | succ B =>
        simp only [Nat.add_sub_cancel, natToBitsLSB]
        have : ∀ n, List.replicate n false = natToBitsLSB n 0 := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => simp [List.replicate_succ, natToBitsLSB, ih]
        simp [this]
  have hlast : List.replicate B true = natToBitsLSB B (2 ^ B - 1) := by
    have : ∀ n, List.replicate n true = natToBitsLSB n (2 ^ n - 1) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          have hodd : (2 ^ (n + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
          have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by rw [Nat.pow_succ]; omega
          simp [List.replicate_succ, natToBitsLSB, hodd, hdiv, ih]
    exact this B
  cases ps with
  | none => exact absurd rfl hps
  | zero | one | j | j1 =>
      cases ts <;> cases pol <;>
        simp [evalLitTmpl, litTmplRawBits, cellLitT, selTimeBits, selPosBits, cellVar,
          ht, ht1, hj, hj1, hzero, hone, hlast, Lit.eval]

private lemma CNF_eval_append (α : ℕ → Bool) (φ ψ : CNF) :
    (φ ++ ψ).eval α = (φ.eval α && ψ.eval α) := by
  simp [CNF.eval, List.all_append]

private lemma CNF_eval_flatMap {β : Type} (α : ℕ → Bool) (xs : List β) (f : β → CNF) :
    CNF.eval α (xs.flatMap f) = true ↔ ∀ x ∈ xs, CNF.eval α (f x) = true := by
  simp [CNF.eval, List.all_eq_true]

private lemma eval_evalProgTmpl_true (α : ℕ → Bool) (B : ℕ)
    (tBits t1Bits jBits j1Bits : List Bool) (pt : ProgTmpl) :
    (evalProgTmpl B tBits t1Bits jBits j1Bits pt).eval α = true ↔
      ∀ ct ∈ pt, (evalClauseTmpl B tBits t1Bits jBits j1Bits ct).eval α = true := by
  simp [evalProgTmpl, CNF.eval, List.all_eq_true]

/-- Main characterization of `tableauCNF`: when `2 ^ B` exceeds `x.length + P + T_m + 1`,
`tableauCNF B P x` is satisfiable iff there exists a witness `w` with `w.length ≤ P` such that
`microStep` reaches a halted accepting configuration (output `[true]`) within `2 ^ B - 1` steps. -/
theorem tableauCNF_satisfiable_iff (B P : ℕ) (x : List Bool)
    (hB : 1 ≤ B) (hXP : x.length + P < 2 ^ B)
    (haccept_time : ∀ w : List Bool, w.length ≤ P →
      (∃ t v S, (flip bind spec.tm.step)^[t]
          (some (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm))) =
          some ⟨none, v, S⟩ ∧ S spec.tm.k₁ = [spec.e₁.symm true]) →
      ∃ t v S, t * tmMaxMicro spec.tm ≤ 2 ^ B - 1 ∧
        (∀ i ≤ t * tmMaxMicro spec.tm, ∀ k,
          (((microStep spec.tm)^[i]
            (toMicroCfg spec.tm
              (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm)))).stk k).length
            < 2 ^ B) ∧
        (flip bind spec.tm.step)^[t]
          (some (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm))) =
          some ⟨none, v, S⟩ ∧ S spec.tm.k₁ = [spec.e₁.symm true]) :
    (spec.tableauCNF B P x).Satisfiable ↔
      ∃ w : List Bool, w.length ≤ P ∧
        ∃ t v S,
          (flip bind spec.tm.step)^[t]
            (some (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm))) =
            some ⟨none, v, S⟩ ∧ S spec.tm.k₁ = [spec.e₁.symm true] := by
  classical
  have hzeroB : List.replicate B false = natToBitsLSB B 0 := by
    have : ∀ n, List.replicate n false = natToBitsLSB n 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, natToBitsLSB, ih]
    exact this B
  have h2B_pos : 2 ≤ 2 ^ B := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hB
    simpa using this
  constructor
  · -- Soundness: extract witness `w` and simulate `microStep` from a satisfying assignment `α`.
    rintro ⟨α, hsat⟩
    simp only [tableauCNF, CNF_eval_append, Bool.and_eq_true] at hsat
    rcases hsat with ⟨⟨⟨⟨⟨⟨hp0, hp1a⟩, hp1b⟩, hp1c⟩, hp2⟩, hp3⟩, hp4⟩
    rw [eval_evalProgTmpl_true] at hp0
    rw [CNF_eval_flatMap] at hp1a hp1b hp1c hp2 hp3 hp4
    -- Extract unique control state `C t` at each `t < 2 ^ B`.
    have hctrl_ex : ∀ t < 2 ^ B, ∃ c : MicroCtrl spec.tm, α (spec.ctrlVar B c t) = true := by
      intro t ht
      have ht2 := hp2 t (List.mem_range.mpr ht)
      rw [CNF_eval_append, Bool.and_eq_true, eval_evalProgTmpl_true] at ht2
      have hlo := ht2.1 (spec.ctrlEnum.map (fun c => spec.ctrlLitT c .t true)) (by
        simp [ctrlUniqTmpl])
      simp only [evalClauseTmpl, Clause.eval, List.any_eq_true, List.mem_map] at hlo
      rcases hlo with ⟨_, ⟨_, ⟨c, _, rfl⟩, rfl⟩, hev⟩
      refine ⟨c, ?_⟩
      rw [spec.eval_ctrlLitT rfl hzeroB c .t true] at hev; simpa using hev
    have hctrl_uniq : ∀ t < 2 ^ B, ∀ c₁ c₂ : MicroCtrl spec.tm,
        α (spec.ctrlVar B c₁ t) = true → α (spec.ctrlVar B c₂ t) = true → c₁ = c₂ := by
      intro t ht c₁ c₂ h₁ h₂
      by_contra hne
      have ht2 := hp2 t (List.mem_range.mpr ht)
      rw [CNF_eval_append, Bool.and_eq_true, eval_evalProgTmpl_true] at ht2
      have hcl := ht2.1 [spec.ctrlLitT c₁ .t false, spec.ctrlLitT c₂ .t false] (by
        simp only [ctrlUniqTmpl, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact Or.inr (Or.inl ⟨c₁, spec.mem_ctrlEnum c₁, c₂, ⟨spec.mem_ctrlEnum c₂, hne⟩, rfl⟩))
      simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl hzeroB, h₁, h₂] at hcl
      simp at hcl
    -- Extract unique cell value at each `(k, j, t)` with `j, t < 2 ^ B`.
    have hcell_ex : ∀ k j t, j < 2 ^ B → t < 2 ^ B →
        ∃ a : Option (spec.tm.Γ k), α (spec.cellVar B k a j t) = true := by
      intro k j t hj ht
      have hjt := hp3 t (List.mem_range.mpr ht)
      rw [CNF_eval_flatMap] at hjt
      have hcl := hjt j (List.mem_range.mpr hj)
      rw [eval_evalProgTmpl_true] at hcl
      have hlo := hcl ((spec.cellVals k).map (fun a => spec.cellLitT k a .t .j true)) (by
        simp only [cellUniqTmpl, List.mem_flatMap, List.mem_cons]
        exact ⟨k, spec.mem_ksEnum k, Or.inl rfl⟩)
      simp only [evalClauseTmpl, Clause.eval, List.any_eq_true, List.mem_map] at hlo
      rcases hlo with ⟨_, ⟨_, ⟨a, _, rfl⟩, rfl⟩, hev⟩
      refine ⟨a, ?_⟩
      rw [spec.eval_cellLitT hB rfl hzeroB rfl hzeroB k a .t .j true (by intro h; cases h)] at hev; simpa using hev
    have hcell_uniq : ∀ k j t, j < 2 ^ B → t < 2 ^ B → ∀ a₁ a₂ : Option (spec.tm.Γ k),
        α (spec.cellVar B k a₁ j t) = true → α (spec.cellVar B k a₂ j t) = true → a₁ = a₂ := by
      intro k j t hj ht a₁ a₂ h₁ h₂
      by_contra hne
      have hjt := hp3 t (List.mem_range.mpr ht)
      rw [CNF_eval_flatMap] at hjt
      have hcl := hjt j (List.mem_range.mpr hj)
      rw [eval_evalProgTmpl_true] at hcl
      have hpair := hcl [spec.cellLitT k a₁ .t .j false, spec.cellLitT k a₂ .t .j false] (by
        simp only [cellUniqTmpl, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨k, spec.mem_ksEnum k, Or.inr ⟨a₁, spec.mem_cellVals k a₁,
          a₂, ⟨spec.mem_cellVals k a₂, hne⟩, rfl⟩⟩)
      simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, Bool.or_false] at hpair
      rw [spec.eval_cellLitT hB rfl hzeroB rfl hzeroB k _ .t .j false (by intro h; cases h),
        spec.eval_cellLitT hB rfl hzeroB rfl hzeroB k _ .t .j false (by intro h; cases h), h₁, h₂] at hpair
      simp at hpair
    -- Define decoded control and cell functions.
    let C : ℕ → MicroCtrl spec.tm := fun t =>
      if ht : t < 2 ^ B then Classical.choose (hctrl_ex t ht)
      else (none, spec.tm.initialState, fun _ => none)
    have hC_sat : ∀ t < 2 ^ B, α (spec.ctrlVar B (C t) t) = true := fun t ht => by
      simp only [C, ht, ↓reduceDIte]; exact Classical.choose_spec (hctrl_ex t ht)
    have hC_eq : ∀ t < 2 ^ B, ∀ c, α (spec.ctrlVar B c t) = true → C t = c := fun t ht c hc =>
      hctrl_uniq t ht (C t) c (hC_sat t ht) hc
    let M : (k : spec.tm.K) → ℕ → ℕ → Option (spec.tm.Γ k) := fun k j t =>
      if h : j < 2 ^ B ∧ t < 2 ^ B then Classical.choose (hcell_ex k j t h.1 h.2)
      else none
    have hM_sat : ∀ k j t, j < 2 ^ B → t < 2 ^ B → α (spec.cellVar B k (M k j t) j t) = true :=
      fun k j t hj ht => by simp only [M, hj, ht, and_self, ↓reduceDIte]; exact Classical.choose_spec (hcell_ex k j t hj ht)
    have hM_eq : ∀ k j t, j < 2 ^ B → t < 2 ^ B → ∀ a, α (spec.cellVar B k a j t) = true → M k j t = a :=
      fun k j t hj ht a ha => hcell_uniq k j t hj ht (M k j t) a (hM_sat k j t hj ht) ha
    -- Top consistency: `(C t).2.2 k = M k 0 t`.
    have htop : ∀ t < 2 ^ B, ∀ k, (C t).2.2 k = M k 0 t := by
      intro t ht k
      have ht2 := hp2 t (List.mem_range.mpr ht)
      rw [CNF_eval_append, Bool.and_eq_true, eval_evalProgTmpl_true] at ht2
      have hcl := ht2.1 [spec.ctrlLitT (C t) .t false, spec.cellLitT k ((C t).2.2 k) .t .zero true] (by
        simp only [ctrlUniqTmpl, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.mem_map]
        exact Or.inr (Or.inr ⟨C t, spec.mem_ctrlEnum _, k, spec.mem_ksEnum k, rfl⟩))
      simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl hzeroB,
        spec.eval_cellLitT hB rfl hzeroB hzeroB hzeroB k _ .t .zero true (by intro h; cases h),
        hC_sat t ht] at hcl
      exact (hM_eq k 0 t (by omega) ht _ (by simpa using hcl)).symm
    -- Control transition consistency.
    have hctrans : ∀ t, t + 1 < 2 ^ B →
        ((C (t + 1)).1, (C (t + 1)).2.1) = microNextPCState spec.tm (C t) := by
      intro t ht
      by_contra hne
      have ht2 := hp2 t (List.mem_range.mpr (by omega))
      rw [CNF_eval_append, Bool.and_eq_true] at ht2
      have htr := ht2.2
      simp only [ht, ↓reduceIte, eval_evalProgTmpl_true] at htr
      have hcl := htr [spec.ctrlLitT (C t) .t false, spec.ctrlLitT (C (t + 1)) .t1 false] (by
        simp only [ctrlTransTmpl, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨C t, spec.mem_ctrlEnum _, C (t + 1), ⟨spec.mem_ctrlEnum _, hne⟩, rfl⟩)
      simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl, hC_sat t (by omega),
        hC_sat (t + 1) ht] at hcl
      simp at hcl
    -- Stack transition consistency.
    have hpush_guard : ∀ t, t + 1 < 2 ^ B → ∀ k b,
        microStepOp spec.tm (C t) k = .push b → M k (2 ^ B - 1) t = none := by
      intro t ht k b hop
      have ht4 := hp4 t (List.mem_range.mpr (by omega))
      rw [CNF_eval_append, CNF_eval_append, Bool.and_eq_true, Bool.and_eq_true] at ht4
      have hsl := ht4.2
      rw [eval_evalProgTmpl_true] at hsl
      have hcl := hsl [spec.ctrlLitT (C t) .t false, spec.cellLitT k none .t .j true] (by
        simp only [stackLastTmpl, List.mem_flatMap]
        refine ⟨C t, spec.mem_ctrlEnum _, k, spec.mem_ksEnum k, ?_⟩
        rw [hop]; simp)
      simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
        spec.eval_cellLitT hB rfl rfl rfl hzeroB k _ .t .j true (by intro h; cases h),
        hC_sat t (by omega)] at hcl
      exact hM_eq k (2 ^ B - 1) t (by omega) (by omega) none (by simpa using hcl)
    have hnoop_cell : ∀ t, t + 1 < 2 ^ B → ∀ k j, j < 2 ^ B →
        microStepOp spec.tm (C t) k = .noop → M k j (t + 1) = M k j t := by
      intro t ht k j hj hop
      have ht4 := hp4 t (List.mem_range.mpr (by omega))
      rw [CNF_eval_append, CNF_eval_append, Bool.and_eq_true, Bool.and_eq_true] at ht4
      by_cases hjlt : j < 2 ^ B - 1
      · have hst := ht4.1.2
        rw [CNF_eval_flatMap] at hst
        have hstj := hst j (List.mem_range.mpr hjlt)
        rw [eval_evalProgTmpl_true] at hstj
        have hcl := hstj [spec.ctrlLitT (C t) .t false, spec.cellLitT k (M k j t) .t .j false,
          spec.cellLitT k (M k j t) .t1 .j true] (by
          simp only [stackStepTmpl, List.mem_flatMap]
          refine ⟨C t, spec.mem_ctrlEnum _, k, spec.mem_ksEnum k, ?_⟩
          rw [hop]; simp only [List.mem_map]; exact ⟨M k j t, spec.mem_cellVals k _, rfl⟩)
        simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
          spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t .j false (by intro h; cases h),
          spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t1 .j true (by intro h; cases h),
          hC_sat t (by omega), hM_sat k j t hj (by omega)] at hcl
        exact hM_eq k j (t + 1) hj ht _ (by simpa using hcl)
      · have hjeq : j = 2 ^ B - 1 := by omega
        subst hjeq
        have hst := ht4.2
        rw [eval_evalProgTmpl_true] at hst
        have hcl := hst [spec.ctrlLitT (C t) .t false, spec.cellLitT k (M k (2 ^ B - 1) t) .t .j false,
          spec.cellLitT k (M k (2 ^ B - 1) t) .t1 .j true] (by
          simp only [stackLastTmpl, List.mem_flatMap]
          refine ⟨C t, spec.mem_ctrlEnum _, k, spec.mem_ksEnum k, ?_⟩
          rw [hop]; simp only [List.mem_map]; exact ⟨M k (2 ^ B - 1) t, spec.mem_cellVals k _, rfl⟩)
        simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
          spec.eval_cellLitT hB rfl rfl rfl hzeroB k _ .t .j false (by intro h; cases h),
          spec.eval_cellLitT hB rfl rfl rfl hzeroB k _ .t1 .j true (by intro h; cases h),
          hC_sat t (by omega), hM_sat k (2 ^ B - 1) t (by omega) (by omega)] at hcl
        exact hM_eq k (2 ^ B - 1) (t + 1) (by omega) ht _ (by simpa using hcl)
    have hpush_cell : ∀ t, t + 1 < 2 ^ B → ∀ k b,
        microStepOp spec.tm (C t) k = .push b →
        M k 0 (t + 1) = some b ∧ ∀ j, j + 1 < 2 ^ B → M k (j + 1) (t + 1) = M k j t := by
      intro t ht k b hop
      have ht4 := hp4 t (List.mem_range.mpr (by omega))
      rw [CNF_eval_append, CNF_eval_append, Bool.and_eq_true, Bool.and_eq_true] at ht4
      constructor
      · have hz := ht4.1.1
        rw [eval_evalProgTmpl_true] at hz
        have hcl := hz [spec.ctrlLitT (C t) .t false, spec.cellLitT k (some b) .t1 .zero true] (by
          simp only [stackZeroTmpl, List.mem_flatMap]
          refine ⟨C t, spec.mem_ctrlEnum _, k, spec.mem_ksEnum k, ?_⟩
          rw [hop]; simp)
        simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
          spec.eval_cellLitT hB rfl rfl hzeroB hzeroB k _ .t1 .zero true (by intro h; cases h),
          hC_sat t (by omega)] at hcl
        exact hM_eq k 0 (t + 1) (by omega) ht _ (by simpa using hcl)
      · intro j hj
        have hst := ht4.1.2
        rw [CNF_eval_flatMap] at hst
        have hstj := hst j (List.mem_range.mpr (by omega))
        rw [eval_evalProgTmpl_true] at hstj
        have hcl := hstj [spec.ctrlLitT (C t) .t false, spec.cellLitT k (M k j t) .t .j false,
          spec.cellLitT k (M k j t) .t1 .j1 true] (by
          simp only [stackStepTmpl, List.mem_flatMap]
          refine ⟨C t, spec.mem_ctrlEnum _, k, spec.mem_ksEnum k, ?_⟩
          rw [hop]; simp only [List.mem_map]; exact ⟨M k j t, spec.mem_cellVals k _, rfl⟩)
        simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
          spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t .j false (by intro h; cases h),
          spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t1 .j1 true (by intro h; cases h),
          hC_sat t (by omega), hM_sat k j t (by omega) (by omega)] at hcl
        exact hM_eq k (j + 1) (t + 1) hj ht _ (by simpa using hcl)
    have hpop_cell : ∀ t, t + 1 < 2 ^ B → ∀ k,
        microStepOp spec.tm (C t) k = .pop →
        M k (2 ^ B - 1) (t + 1) = none ∧ ∀ j, j + 1 < 2 ^ B → M k j (t + 1) = M k (j + 1) t := by
      intro t ht k hop
      have ht4 := hp4 t (List.mem_range.mpr (by omega))
      rw [CNF_eval_append, CNF_eval_append, Bool.and_eq_true, Bool.and_eq_true] at ht4
      constructor
      · have hst := ht4.2
        rw [eval_evalProgTmpl_true] at hst
        have hcl := hst [spec.ctrlLitT (C t) .t false, spec.cellLitT k none .t1 .j true] (by
          simp only [stackLastTmpl, List.mem_flatMap]
          refine ⟨C t, spec.mem_ctrlEnum _, k, spec.mem_ksEnum k, ?_⟩
          rw [hop]; simp)
        simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
          spec.eval_cellLitT hB rfl rfl rfl hzeroB k _ .t1 .j true (by intro h; cases h),
          hC_sat t (by omega)] at hcl
        exact hM_eq k (2 ^ B - 1) (t + 1) (by omega) ht none (by simpa using hcl)
      · intro j hj
        have hst := ht4.1.2
        rw [CNF_eval_flatMap] at hst
        have hstj := hst j (List.mem_range.mpr (by omega))
        rw [eval_evalProgTmpl_true] at hstj
        have hcl := hstj [spec.ctrlLitT (C t) .t false, spec.cellLitT k (M k (j + 1) t) .t .j1 false,
          spec.cellLitT k (M k (j + 1) t) .t1 .j true] (by
          simp only [stackStepTmpl, List.mem_flatMap]
          refine ⟨C t, spec.mem_ctrlEnum _, k, spec.mem_ksEnum k, ?_⟩
          rw [hop]; simp only [List.mem_map]; exact ⟨M k (j + 1) t, spec.mem_cellVals k _, rfl⟩)
        simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
          spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t .j1 false (by intro h; cases h),
          spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t1 .j true (by intro h; cases h),
          hC_sat t (by omega), hM_sat k (j + 1) t hj (by omega)] at hcl
        exact hM_eq k j (t + 1) (by omega) ht _ (by simpa using hcl)
    -- Extract initial witness `w` from `M k₀ (x.length + r) 0` for `r < P`.
    have hw_slot : ∀ r < P,
        M spec.tm.k₀ (x.length + r) 0 = none ∨
        ∃ b : Bool, M spec.tm.k₀ (x.length + r) 0 = some (spec.e₀.symm (.inr b)) := by
      intro r hr
      have hcl := hp1b r (List.mem_range.mpr hr)
      rw [eval_evalProgTmpl_true] at hcl
      have hdisj := hcl [spec.cellLitT spec.tm.k₀ (some (spec.e₀.symm (.inr false))) .zero .j true,
          spec.cellLitT spec.tm.k₀ (some (spec.e₀.symm (.inr true))) .zero .j true,
          spec.cellLitT spec.tm.k₀ none .zero .j true] (by simp [initPMarkTmpl])
      simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, Bool.or_false,
        spec.eval_cellLitT hB hzeroB hzeroB rfl rfl spec.tm.k₀ _ .zero .j true (by intro h; cases h),
        Bool.or_eq_true, beq_true] at hdisj
      rcases hdisj with hf | ht' | hn
      · exact Or.inr ⟨false, hM_eq _ _ 0 (by omega) (by omega) _ hf⟩
      · exact Or.inr ⟨true, hM_eq _ _ 0 (by omega) (by omega) _ ht'⟩
      · exact Or.inl (hM_eq _ _ 0 (by omega) (by omega) none hn)
    have hw_mono : ∀ r < P,
        M spec.tm.k₀ (x.length + r) 0 = none → M spec.tm.k₀ (x.length + r + 1) 0 = none := by
      intro r hr hnone
      have hcl := hp1b r (List.mem_range.mpr hr)
      rw [eval_evalProgTmpl_true] at hcl
      have himp := hcl [spec.cellLitT spec.tm.k₀ none .zero .j false,
          spec.cellLitT spec.tm.k₀ none .zero .j1 true] (by simp [initPMarkTmpl])
      simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, Bool.or_false,
        spec.eval_cellLitT hB hzeroB hzeroB rfl rfl spec.tm.k₀ _ .zero .j false (by intro h; cases h),
        spec.eval_cellLitT hB hzeroB hzeroB rfl rfl spec.tm.k₀ _ .zero .j1 true (by intro h; cases h)] at himp
      have hsat_n : α (spec.cellVar B spec.tm.k₀ none (x.length + r) 0) = true := by
        rw [← hnone]; exact hM_sat _ _ 0 (by omega) (by omega)
      rw [hsat_n] at himp
      exact hM_eq _ _ 0 (by omega) (by omega) none (by simpa using himp)
    -- Extract the contiguous prefix `w` from slots `x.length .. x.length + P - 1`.
    have hex_w : ∀ m : ℕ, ∀ (base : ℕ), base + m ≤ x.length + P → x.length ≤ base →
        (∀ r, base ≤ x.length + r → r < P →
          M spec.tm.k₀ (x.length + r) 0 = none →
          ∀ s, r ≤ s → s < P → M spec.tm.k₀ (x.length + s) 0 = none) →
        ∃ w : List Bool, w.length ≤ m ∧
          (∀ (i : ℕ) (hi : i < w.length), M spec.tm.k₀ (base + i) 0 = some (spec.e₀.symm (.inr w[i]))) ∧
          (∀ i, w.length ≤ i → i < m → M spec.tm.k₀ (base + i) 0 = none) := by
      intro m; induction m with
      | zero =>
          intro base _ _ _
          exact ⟨[], le_rfl, fun i hi => by simp at hi, fun i _ hi => by omega⟩
      | succ m ih =>
          intro base hbm hlb hmon
          have hr_lt : base - x.length < P := by omega
          have hbase_eq : x.length + (base - x.length) = base := by omega
          rcases hw_slot (base - x.length) hr_lt with hnone | ⟨b, hb⟩
          · rw [hbase_eq] at hnone
            refine ⟨[], by simp, fun i hi => by simp at hi, fun i _ hi => ?_⟩
            have hle := hmon (base - x.length) (by omega) hr_lt (by rw [hbase_eq]; exact hnone)
              (base - x.length + i) (by omega) (by omega)
            rw [show x.length + (base - x.length + i) = base + i by omega] at hle
            exact hle
          · rw [hbase_eq] at hb
            rcases ih (base + 1) (by omega) (by omega) (fun r hr1 hr2 hn s hrs hs =>
                hmon r (by omega) hr2 hn s hrs hs) with ⟨w', hwlen, hsome, hnil⟩
            refine ⟨b :: w', by simp only [List.length_cons]; omega, ?_, ?_⟩
            · intro i hi
              cases i with
              | zero => simpa using hb
              | succ i =>
                  simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
                  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsome i hi
            · intro i hlo hhi
              cases i with
              | zero => simp at hlo
              | succ i =>
                  simp only [List.length_cons, Nat.succ_le_succ_iff] at hlo
                  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnil i hlo (by omega)
    have hmon_all : ∀ r, x.length ≤ x.length + r → r < P →
        M spec.tm.k₀ (x.length + r) 0 = none →
        ∀ s, r ≤ s → s < P → M spec.tm.k₀ (x.length + s) 0 = none := by
      intro r _ _ hnone s hrs hs
      induction s with
      | zero =>
          have hr0 : r = 0 := by omega
          subst hr0; exact hnone
      | succ s ih =>
          by_cases heq : r = s + 1
          · subst heq; exact hnone
          · exact hw_mono s (by omega) (ih (by omega) (by omega))
    rcases hex_w P x.length le_rfl le_rfl hmon_all with ⟨w, hwlen, hwsome, hwnone⟩
    -- Prove initial row matches `initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm)`.
    let cfg₀ := initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm)
    have hinit_row : ∀ k j, j < 2 ^ B → M k j 0 = (cfg₀.stk k)[j]? := by
      intro k j hj
      by_cases hk : k = spec.tm.k₀
      · subst hk
        have hstk : cfg₀.stk spec.tm.k₀ = (x.map (fun b => spec.e₀.symm (.inl b))) ++
            (w.map (fun b => spec.e₀.symm (.inr b))) := by
          simp [cfg₀, initList, Turing.initList, pairBoolEncoding, encodingProd, encodingList,
            List.map_append, List.map_map, Function.comp_def]
        rw [hstk]
        by_cases hjx : j < x.length
        · have hmem : (x[j], j) ∈ x.zipIdx := by
            exact List.mem_zipIdx_iff_getElem?.mpr (by simp)
          have hcl := hp1a (x[j], j) hmem
          rw [eval_evalProgTmpl_true] at hcl
          have hu := hcl [spec.cellLitT spec.tm.k₀ (some (spec.e₀.symm (.inl x[j]))) .zero .j true]
            (by simp [initXBitTmpl])
          simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
            List.any_nil, Bool.or_false,
            spec.eval_cellLitT hB hzeroB hzeroB rfl rfl spec.tm.k₀ _ .zero .j true (by intro h; cases h)] at hu
          have hmeq := hM_eq spec.tm.k₀ j 0 hj (by omega) _ (by simpa using hu)
          rw [hmeq, List.getElem?_append_left (by simp [hjx]), List.getElem?_map,
            List.getElem?_eq_getElem hjx]
          rfl
        · by_cases hjp : j < x.length + w.length
          · have hws := hwsome (j - x.length) (by omega)
            rw [show x.length + (j - x.length) = j by omega] at hws
            rw [hws, List.getElem?_append_right (by simp; omega)]
            simp only [List.length_map, List.getElem?_map,
              List.getElem?_eq_getElem (show j - x.length < w.length by omega)]
            rfl
          · have hright : ((x.map (fun b => spec.e₀.symm (.inl b))) ++
                (w.map (fun b => spec.e₀.symm (.inr b))))[j]? = none := by
              rw [List.getElem?_eq_none (by simp; omega)]
            rw [hright]
            by_cases hjxp : j < x.length + P
            · have hwn := hwnone (j - x.length) (by omega) (by omega)
              rw [show x.length + (j - x.length) = j by omega] at hwn
              exact hwn
            · have hr : j - (x.length + P) < 2 ^ B - (x.length + P) := by omega
              have hcl := hp1c (j - (x.length + P)) (List.mem_range.mpr hr)
              rw [eval_evalProgTmpl_true] at hcl
              have hu := hcl [spec.cellLitT spec.tm.k₀ none .zero .j true] (by
                simp [initTailTmpl, spec.mem_ksEnum])
              simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
                List.any_nil, Bool.or_false,
                spec.eval_cellLitT hB hzeroB hzeroB rfl hzeroB spec.tm.k₀ _ .zero .j true (by intro h; cases h)] at hu
              rw [show x.length + P + (j - (x.length + P)) = j by omega] at hu
              exact hM_eq spec.tm.k₀ j 0 hj (by omega) none (by simpa using hu)
      · have hstk : cfg₀.stk k = [] := by
          simp [cfg₀, initList, Turing.initList, hk]
        rw [hstk, List.getElem?_nil]
        by_cases hjx : j < x.length
        · have hmem : (x[j], j) ∈ x.zipIdx := by
            exact List.mem_zipIdx_iff_getElem?.mpr (by simp)
          have hcl := hp1a (x[j], j) hmem
          rw [eval_evalProgTmpl_true] at hcl
          have hu := hcl [spec.cellLitT k none .zero .j true] (by
            simp only [initXBitTmpl, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact Or.inr ⟨k, ⟨spec.mem_ksEnum k, hk⟩, rfl⟩)
          simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
            List.any_nil, Bool.or_false,
            spec.eval_cellLitT hB hzeroB hzeroB rfl rfl k _ .zero .j true (by intro h; cases h)] at hu
          exact hM_eq k j 0 hj (by omega) none (by simpa using hu)
        · by_cases hjxp : j < x.length + P
          · have hcl := hp1b (j - x.length) (List.mem_range.mpr (by omega))
            rw [eval_evalProgTmpl_true] at hcl
            have hu := hcl [spec.cellLitT k none .zero .j true] (by
              simp only [initPMarkTmpl, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq]
              exact Or.inr (Or.inr ⟨k, ⟨spec.mem_ksEnum k, hk⟩, rfl⟩))
            simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
              List.any_nil, Bool.or_false,
              spec.eval_cellLitT hB hzeroB hzeroB rfl rfl k _ .zero .j true (by intro h; cases h)] at hu
            rw [show x.length + (j - x.length) = j by omega] at hu
            exact hM_eq k j 0 hj (by omega) none (by simpa using hu)
          · have hcl := hp1c (j - (x.length + P)) (List.mem_range.mpr (by omega))
            rw [eval_evalProgTmpl_true] at hcl
            have hu := hcl [spec.cellLitT k none .zero .j true] (by
              simp [initTailTmpl, spec.mem_ksEnum])
            simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
              List.any_nil, Bool.or_false,
              spec.eval_cellLitT hB hzeroB hzeroB rfl hzeroB k _ .zero .j true (by intro h; cases h)] at hu
            rw [show x.length + P + (j - (x.length + P)) = j by omega] at hu
            exact hM_eq k j 0 hj (by omega) none (by simpa using hu)
    -- Prove by induction on `t < 2 ^ B` that row `t` matches `(microStep spec.tm)^[t] (toMicroCfg cfg₀)`.
    have hsim : ∀ t < 2 ^ B,
        let cfg := (microStep spec.tm)^[t] (toMicroCfg spec.tm cfg₀)
        (C t).1 = cfg.pc ∧ (C t).2.1 = cfg.var ∧
        (∀ k, (cfg.stk k).length ≤ 2 ^ B) ∧
        (∀ k j, j < 2 ^ B → M k j t = (cfg.stk k)[j]?) := by
      intro t
      induction t with
      | zero =>
          intro _
          have hinitC := hp0 ((spec.ctrlEnum.filter (fun c =>
              decide (c.1 = some (microEntry spec.tm spec.tm.main)) &&
              decide (c.2.1 = spec.tm.initialState))).map (fun c => spec.ctrlLitT c .zero true)) (by
            simp [initCtrlTmpl])
          simp only [evalClauseTmpl, Clause.eval, List.any_eq_true, List.mem_map,
            List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hinitC
          rcases hinitC with ⟨_, ⟨_, ⟨c, ⟨_, hc1, hc2⟩, rfl⟩, rfl⟩, hev⟩
          rw [spec.eval_ctrlLitT hzeroB hzeroB] at hev
          have hC0 : C 0 = c := hC_eq 0 (by omega) c (by simpa using hev)
          refine ⟨?_, ?_, ?_, hinit_row⟩
          · rw [hC0]; exact hc1
          · rw [hC0]; exact hc2
          · intro k
            by_cases hk : k = spec.tm.k₀
            · subst hk
              simp [toMicroCfg, cfg₀, initList, Turing.initList, pairBoolEncoding,
                encodingProd, encodingList]; omega
            · simp [toMicroCfg, cfg₀, initList, Turing.initList, hk]
      | succ t ih =>
          intro ht1
          rcases ih (by omega) with ⟨hcpc, hcvar, hclen, hcmem⟩
          set cfg := (microStep spec.tm)^[t] (toMicroCfg spec.tm cfg₀)
          have hctops : ∀ k, (C t).2.2 k = (cfg.stk k).head? := fun k => by
            rw [htop t (by omega) k, hcmem k 0 (by omega), List.head?_eq_getElem?]
          have hC_eq_cfg : C t = (cfg.pc, cfg.var, fun k => (cfg.stk k).head?) :=
            Prod.ext hcpc (Prod.ext hcvar (funext hctops))
          have hstep_eq : (microStep spec.tm)^[t + 1] (toMicroCfg spec.tm cfg₀) =
              microStep spec.tm cfg := by
            rw [Function.iterate_succ_apply']
          have hnxt := hctrans t ht1
          rw [hC_eq_cfg] at hnxt
          have hstk_next : ∀ k, ((microStep spec.tm cfg).stk k).length ≤ 2 ^ B ∧
              ∀ j, j < 2 ^ B → M k j (t + 1) = ((microStep spec.tm cfg).stk k)[j]? := by
            intro k
            change (applyStackOp (microStepOp spec.tm (cfg.pc, cfg.var, fun k => (cfg.stk k).head?) k) (cfg.stk k)).length ≤ 2 ^ B ∧
              ∀ j, j < 2 ^ B → M k j (t + 1) =
                (applyStackOp (microStepOp spec.tm (cfg.pc, cfg.var, fun k => (cfg.stk k).head?) k) (cfg.stk k))[j]?
            cases hop : microStepOp spec.tm (C t) k with
            | noop =>
                have hopC := hop
                rw [hC_eq_cfg] at hop
                simp only [hop, applyStackOp]
                exact ⟨hclen k, fun j hj => by rw [hnoop_cell t ht1 k j hj hopC, hcmem k j hj]⟩
            | push b =>
                have hopC := hop
                have hguard := hpush_guard t ht1 k b hopC
                rw [hC_eq_cfg] at hop
                have hlast_none : (cfg.stk k)[2 ^ B - 1]? = none := by
                  rw [← hcmem k (2 ^ B - 1) (by omega), hguard]
                have hlt_len : (cfg.stk k).length < 2 ^ B := by
                  have hle := hclen k
                  by_contra hge
                  have heq : (cfg.stk k).length = 2 ^ B := by omega
                  rw [List.getElem?_eq_getElem (by omega)] at hlast_none
                  cases hlast_none
                have ⟨h0, hs⟩ := hpush_cell t ht1 k b hopC
                simp only [hop, applyStackOp, List.length_cons]
                refine ⟨by omega, fun j hj => ?_⟩
                cases j with
                | zero => simpa using h0
                | succ j => rw [hs j hj, hcmem k j (by omega)]; rfl
            | pop =>
                have hopC := hop
                rw [hC_eq_cfg] at hop
                have ⟨hl, hs⟩ := hpop_cell t ht1 k hopC
                simp only [hop, applyStackOp, List.length_tail]
                refine ⟨by have := hclen k; omega, fun j hj => ?_⟩
                by_cases hjlt : j + 1 < 2 ^ B
                · rw [hs j hjlt, hcmem k (j + 1) hjlt, List.getElem?_tail]
                · have hjeq : j = 2 ^ B - 1 := by omega
                  subst hjeq
                  rw [hl, List.getElem?_tail]
                  have hle := hclen k
                  rw [List.getElem?_eq_none (by omega)]
          rw [hstep_eq]
          exact ⟨congrArg Prod.fst hnxt, congrArg Prod.snd hnxt,
            fun k => (hstk_next k).1, fun k j hj => (hstk_next k).2 j hj⟩
    -- At `t = 2 ^ B - 1`, `acceptTmpl` guarantees halted output `[true]`.
    rcases hsim (2 ^ B - 1) (by omega) with ⟨hpc_last, _, _, hmem_last⟩
    set cfgEnd := (microStep spec.tm)^[2 ^ B - 1] (toMicroCfg spec.tm cfg₀)
    have hacc_ctrl := hp0 ((spec.ctrlEnum.filter (fun c => c.1.isNone)).map (fun c => spec.ctrlLitT c .last true)) (by
      simp [acceptTmpl])
    simp only [evalClauseTmpl, Clause.eval, List.any_eq_true, List.mem_map, List.mem_filter] at hacc_ctrl
    rcases hacc_ctrl with ⟨_, ⟨_, ⟨c, ⟨_, hc_none⟩, rfl⟩, rfl⟩, hev⟩
    rw [spec.eval_ctrlLitT hzeroB hzeroB] at hev
    have hC_last : C (2 ^ B - 1) = c := hC_eq (2 ^ B - 1) (by omega) c (by simpa using hev)
    have hpc_none : cfgEnd.pc = none := by rw [← hpc_last, hC_last]; exact Option.isNone_iff_eq_none.mp hc_none
    have hacc_0 := hp0 [spec.cellLitT spec.tm.k₁ (some (spec.e₁.symm true)) .last .zero true] (by
      simp [acceptTmpl])
    simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
      List.any_nil, Bool.or_false,
      spec.eval_cellLitT hB hzeroB hzeroB hzeroB hzeroB spec.tm.k₁ _ .last .zero true (by intro h; cases h)] at hacc_0
    have hslot0 : (cfgEnd.stk spec.tm.k₁)[0]? = some (spec.e₁.symm true) := by
      rw [← hmem_last spec.tm.k₁ 0 (by omega)]
      exact hM_eq spec.tm.k₁ 0 (2 ^ B - 1) (by omega) (by omega) _ (by simpa using hacc_0)
    have hacc_1 := hp0 [spec.cellLitT spec.tm.k₁ none .last .one true] (by
      simp [acceptTmpl])
    simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
      List.any_nil, Bool.or_false,
      spec.eval_cellLitT hB hzeroB hzeroB hzeroB hzeroB spec.tm.k₁ _ .last .one true (by intro h; cases h)] at hacc_1
    have hslot1 : (cfgEnd.stk spec.tm.k₁)[1]? = none := by
      rw [← hmem_last spec.tm.k₁ 1 (by omega)]
      exact hM_eq spec.tm.k₁ 1 (2 ^ B - 1) (by omega) (by omega) none (by simpa using hacc_1)
    have hout_eq : cfgEnd.stk spec.tm.k₁ = [spec.e₁.symm true] := by
      cases hs : cfgEnd.stk spec.tm.k₁ with
      | nil => simp [hs] at hslot0
      | cons a rest =>
          rw [hs] at hslot0 hslot1
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hslot0
          subst hslot0
          cases rest with
          | nil => rfl
          | cons _ _ => simp at hslot1
    have hcfgEnd_eq : (microStep spec.tm)^[2 ^ B - 1] (toMicroCfg spec.tm cfg₀) =
        ⟨none, cfgEnd.var, cfgEnd.stk⟩ := by
      change cfgEnd = ⟨none, cfgEnd.var, cfgEnd.stk⟩
      rw [← hpc_none]
    rcases compileTM_sound spec.tm (2 ^ B - 1) cfg₀ cfgEnd.var cfgEnd.stk hcfgEnd_eq
      with ⟨t, _, htrun⟩
    exact ⟨w, hwlen, t, cfgEnd.var, cfgEnd.stk, htrun, hout_eq⟩
  · -- Completeness: build the assignment `α` directly from the accepting micro-trace.
    intro hex
    rcases hex with ⟨w, hwlen, t, v, S, htrun, hout⟩
    rcases haccept_time w hwlen ⟨t, v, S, htrun, hout⟩
      with ⟨t', v', S', ht'le, hstk_lt, htrun', hout'⟩
    let cfg₀ := initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm)
    let trace : ℕ → MicroCfg spec.tm := fun i => (microStep spec.tm)^[i] (toMicroCfg spec.tm cfg₀)
    have htrace_len : ∀ i < 2 ^ B, ∀ k, ((trace i).stk k).length < 2 ^ B := by
      intro i hi k
      by_cases hle : i ≤ t' * tmMaxMicro spec.tm
      · exact hstk_lt i hle k
      · have hhalt_at : trace (t' * tmMaxMicro spec.tm) = ⟨none, v', S'⟩ :=
          compileTM_complete spec.tm htrun' le_rfl
        have hstep_eq : trace i = ⟨none, v', S'⟩ := by
          have : i = (i - t' * tmMaxMicro spec.tm) + t' * tmMaxMicro spec.tm := by omega
          change (microStep spec.tm)^[i] (toMicroCfg spec.tm cfg₀) = _
          rw [this, Function.iterate_add_apply]
          change (microStep spec.tm)^[i - t' * tmMaxMicro spec.tm] (trace (t' * tmMaxMicro spec.tm)) = _
          rw [hhalt_at, microStep_iter_halted]
        rw [hstep_eq]
        have := hstk_lt (t' * tmMaxMicro spec.tm) le_rfl k
        change ((trace (t' * tmMaxMicro spec.tm)).stk k).length < 2 ^ B at this
        rw [hhalt_at] at this
        exact this
    let ctrlAt : ℕ → MicroCtrl spec.tm := fun i =>
      ((trace i).pc, (trace i).var, fun k => ((trace i).stk k).head?)
    let α : ℕ → Bool := fun vid =>
      decide ((∃ c i, i < 2 ^ B ∧ vid = spec.ctrlVar B c i ∧ c = ctrlAt i) ∨
        (∃ k a j i, j < 2 ^ B ∧ i < 2 ^ B ∧ vid = spec.cellVar B k a j i ∧ a = ((trace i).stk k)[j]?))
    have hα_ctrl : ∀ c i, i < 2 ^ B → α (spec.ctrlVar B c i) = decide (c = ctrlAt i) := by
      intro c i hi
      simp only [α, decide_eq_decide]
      constructor
      · rintro (⟨c', i', hi', heq, rfl⟩ | ⟨k, a, j, i', _, _, heq, _⟩)
        · rcases spec.ctrlVar_inj hi hi' heq with ⟨rfl, rfl⟩; rfl
        · exact absurd heq (spec.ctrlVar_ne_cellVar c k a j i i')
      · intro h; exact Or.inl ⟨c, i, hi, rfl, h⟩
    have hα_cell : ∀ k a j i, j < 2 ^ B → i < 2 ^ B →
        α (spec.cellVar B k a j i) = decide (a = ((trace i).stk k)[j]?) := by
      intro k a j i hj hi
      simp only [α, decide_eq_decide]
      constructor
      · rintro (⟨c, i', _, heq, _⟩ | ⟨k', a', j', i', hj', hi', heq, rfl⟩)
        · exact absurd heq.symm (spec.ctrlVar_ne_cellVar c k a j i' i)
        · rcases spec.cellVar_inj hj hj' hi hi' heq with ⟨hka, rfl, rfl⟩
          cases hka; rfl
      · intro h; exact Or.inr ⟨k, a, j, i, hj, hi, rfl, h⟩
    refine ⟨α, ?_⟩
    simp only [tableauCNF, CNF_eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- Phase 0: initCtrl + accept
      rw [eval_evalProgTmpl_true]
      intro ct hct
      simp only [initCtrlTmpl, acceptTmpl, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hct
      rcases hct with rfl | rfl | rfl | rfl
      · simp only [evalClauseTmpl, Clause.eval, List.any_eq_true, List.mem_map, List.mem_filter,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨evalLitTmpl B (List.replicate B false) (List.replicate B false)
            (List.replicate B false) (List.replicate B false) (spec.ctrlLitT (ctrlAt 0) .zero true),
          ⟨spec.ctrlLitT (ctrlAt 0) .zero true, ⟨ctrlAt 0, ⟨spec.mem_ctrlEnum _, rfl, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [spec.eval_ctrlLitT hzeroB hzeroB, hα_ctrl _ 0 (by omega)]; simp
      · have hlast := compileTM_complete spec.tm htrun' ht'le
        simp only [evalClauseTmpl, Clause.eval, List.any_eq_true, List.mem_map, List.mem_filter]
        have htr_last : trace (2 ^ B - 1) = ⟨none, v', S'⟩ := hlast
        refine ⟨evalLitTmpl B (List.replicate B false) (List.replicate B false)
            (List.replicate B false) (List.replicate B false) (spec.ctrlLitT (ctrlAt (2 ^ B - 1)) .last true),
          ⟨spec.ctrlLitT (ctrlAt (2 ^ B - 1)) .last true,
            ⟨ctrlAt (2 ^ B - 1), ⟨spec.mem_ctrlEnum _, by simp [ctrlAt, htr_last]⟩, rfl⟩, rfl⟩, ?_⟩
        rw [spec.eval_ctrlLitT hzeroB hzeroB, hα_ctrl _ (2 ^ B - 1) (by omega)]; simp
      · have htr_last : trace (2 ^ B - 1) = ⟨none, v', S'⟩ := compileTM_complete spec.tm htrun' ht'le
        simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false,
          spec.eval_cellLitT hB hzeroB hzeroB hzeroB hzeroB spec.tm.k₁ _ .last .zero true (by intro h; cases h),
          hα_cell _ _ 0 (2 ^ B - 1) (by omega) (by omega), htr_last, hout']
        simp
      · have htr_last : trace (2 ^ B - 1) = ⟨none, v', S'⟩ := compileTM_complete spec.tm htrun' ht'le
        simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false,
          spec.eval_cellLitT hB hzeroB hzeroB hzeroB hzeroB spec.tm.k₁ _ .last .one true (by intro h; cases h),
          hα_cell _ _ 1 (2 ^ B - 1) (by omega) (by omega), htr_last, hout']
        simp
    · -- Phase 1a: initXBit
      rw [CNF_eval_flatMap]
      rintro ⟨b, j⟩ hmem
      have hbj : x[j]? = some b := by
        simpa using List.mem_zipIdx_iff_getElem?.mp hmem
      have hj_lt : j < x.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hbj; cases hbj
      have hbj' : x[j] = b := by
        rw [List.getElem?_eq_getElem hj_lt] at hbj; exact Option.some.inj hbj
      rw [eval_evalProgTmpl_true]
      intro ct hct
      simp only [initXBitTmpl, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq] at hct
      rcases hct with rfl | ⟨k, ⟨_, hk⟩, rfl⟩
      · simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false,
          spec.eval_cellLitT hB hzeroB hzeroB rfl rfl spec.tm.k₀ _ .zero .j true (by intro h; cases h),
          hα_cell _ _ j 0 (by omega) (by omega)]
        have hstk₀ : (trace 0).stk spec.tm.k₀ =
            (x.map (fun b => spec.e₀.symm (.inl b))) ++ (w.map (fun b => spec.e₀.symm (.inr b))) := by
          simp [trace, cfg₀, toMicroCfg, initList, Turing.initList, pairBoolEncoding, encodingProd, encodingList,
            List.map_append, List.map_map, Function.comp_def]
        rw [hstk₀, List.getElem?_append_left (by simp [hj_lt]), List.getElem?_map,
          List.getElem?_eq_getElem hj_lt, hbj']; simp
      · simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false,
          spec.eval_cellLitT hB hzeroB hzeroB rfl rfl k _ .zero .j true (by intro h; cases h),
          hα_cell _ _ j 0 (by omega) (by omega)]
        have hstk₀ : (trace 0).stk k = [] := by
          simp [trace, cfg₀, toMicroCfg, initList, Turing.initList, hk]
        simp [hstk₀]
    · -- Phase 1b: initPMark
      rw [CNF_eval_flatMap]
      intro r hr
      have hr_lt : r < P := List.mem_range.mp hr
      rw [eval_evalProgTmpl_true]
      intro ct hct
      simp only [initPMarkTmpl, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq] at hct
      have hstk₀ : (trace 0).stk spec.tm.k₀ =
          (x.map (fun b => spec.e₀.symm (.inl b))) ++ (w.map (fun b => spec.e₀.symm (.inr b))) := by
        simp [trace, cfg₀, toMicroCfg, initList, Turing.initList, pairBoolEncoding, encodingProd, encodingList,
          List.map_append, List.map_map, Function.comp_def]
      rcases hct with rfl | rfl | ⟨k, ⟨_, hk⟩, rfl⟩
      · simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false,
          spec.eval_cellLitT hB hzeroB hzeroB rfl rfl spec.tm.k₀ _ .zero .j true (by intro h; cases h),
          hα_cell _ _ (x.length + r) 0 (by omega) (by omega), hstk₀]
        by_cases hrw : r < w.length
        · rw [List.getElem?_append_right (by simp), List.length_map,
            show x.length + r - x.length = r by omega, List.getElem?_map,
            List.getElem?_eq_getElem hrw]
          cases w[r] <;> simp
        · rw [List.getElem?_eq_none (by simp; omega)]; simp
      · simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false,
          spec.eval_cellLitT hB hzeroB hzeroB rfl rfl spec.tm.k₀ _ .zero .j false (by intro h; cases h),
          spec.eval_cellLitT hB hzeroB hzeroB rfl rfl spec.tm.k₀ _ .zero .j1 true (by intro h; cases h),
          hα_cell _ _ (x.length + r) 0 (by omega) (by omega),
          hα_cell _ _ (x.length + r + 1) 0 (by omega) (by omega), hstk₀]
        by_cases hrw : r < w.length
        · rw [List.getElem?_append_right (by simp), List.length_map,
            show x.length + r - x.length = r by omega, List.getElem?_map,
            List.getElem?_eq_getElem hrw]
          simp
        · have hle_len : ((x.map (fun b => spec.e₀.symm (.inl b))) ++
              (w.map (fun b => spec.e₀.symm (.inr b)))).length ≤ x.length + r + 1 := by
            simp; omega
          rw [List.getElem?_eq_none hle_len]
          simp
      · simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false,
          spec.eval_cellLitT hB hzeroB hzeroB rfl rfl k _ .zero .j true (by intro h; cases h),
          hα_cell _ _ (x.length + r) 0 (by omega) (by omega)]
        have hstk_k : (trace 0).stk k = [] := by
          simp [trace, cfg₀, toMicroCfg, initList, Turing.initList, hk]
        simp [hstk_k]
    · -- Phase 1c: initTail
      rw [CNF_eval_flatMap]
      intro r hr
      have hr_lt : r < 2 ^ B - (x.length + P) := List.mem_range.mp hr
      rw [eval_evalProgTmpl_true]
      intro ct hct
      simp only [initTailTmpl, List.mem_map] at hct
      rcases hct with ⟨k, _, rfl⟩
      simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, Bool.or_false,
        spec.eval_cellLitT hB hzeroB hzeroB rfl hzeroB k _ .zero .j true (by intro h; cases h),
        hα_cell _ _ (x.length + P + r) 0 (by omega) (by omega)]
      by_cases hk : k = spec.tm.k₀
      · subst hk
        have hstk₀ : (trace 0).stk spec.tm.k₀ =
            (x.map (fun b => spec.e₀.symm (.inl b))) ++ (w.map (fun b => spec.e₀.symm (.inr b))) := by
          simp [trace, cfg₀, toMicroCfg, initList, Turing.initList, pairBoolEncoding, encodingProd, encodingList,
            List.map_append, List.map_map, Function.comp_def]
        have hle_len : ((x.map (fun b => spec.e₀.symm (.inl b))) ++
            (w.map (fun b => spec.e₀.symm (.inr b)))).length ≤ x.length + P + r := by
          simp; omega
        rw [hstk₀, List.getElem?_eq_none hle_len]; simp
      · have hstk_k : (trace 0).stk k = [] := by
          simp [trace, cfg₀, toMicroCfg, initList, Turing.initList, hk]
        simp [hstk_k]
    · -- Phase 2: ctrlUniq + ctrlTrans
      rw [CNF_eval_flatMap]
      intro i hi
      have hi_lt : i < 2 ^ B := List.mem_range.mp hi
      rw [CNF_eval_append, Bool.and_eq_true]
      constructor
      · rw [eval_evalProgTmpl_true]
        intro ct hct
        simp only [ctrlUniqTmpl, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.mem_map, List.mem_filter, decide_eq_true_eq] at hct
        rcases hct with rfl | ⟨c₁, _, c₂, ⟨_, hne⟩, rfl⟩ | ⟨c, _, k, _, rfl⟩
        · simp only [evalClauseTmpl, Clause.eval, List.any_eq_true, List.mem_map]
          refine ⟨evalLitTmpl B (natToBitsLSB B i) (List.replicate B false)
              (List.replicate B false) (List.replicate B false) (spec.ctrlLitT (ctrlAt i) .t true),
            ⟨spec.ctrlLitT (ctrlAt i) .t true, ⟨ctrlAt i, spec.mem_ctrlEnum _, rfl⟩, rfl⟩, ?_⟩
          rw [spec.eval_ctrlLitT rfl hzeroB, hα_ctrl _ i hi_lt]; simp
        · simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
            List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl hzeroB, hα_ctrl _ i hi_lt]
          by_cases h1 : c₁ = ctrlAt i
          · subst h1; simp [Ne.symm hne]
          · simp [h1]
        · simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
            List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl hzeroB,
            spec.eval_cellLitT hB rfl hzeroB hzeroB hzeroB k _ .t .zero true (by intro h; cases h),
            hα_ctrl _ i hi_lt, hα_cell _ _ 0 i (by omega) hi_lt]
          by_cases h1 : c = ctrlAt i
          · subst h1; simp [ctrlAt, List.head?_eq_getElem?]
          · simp [h1]
      · by_cases hi1 : i + 1 < 2 ^ B
        · simp only [hi1, ↓reduceIte, eval_evalProgTmpl_true]
          intro ct hct
          simp only [ctrlTransTmpl, List.mem_flatMap, List.mem_map, List.mem_filter,
            decide_eq_true_eq] at hct
          rcases hct with ⟨c₁, _, c₂, ⟨_, hne⟩, rfl⟩
          simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
            List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
            hα_ctrl _ i hi_lt, hα_ctrl _ (i + 1) hi1]
          by_cases h1 : c₁ = ctrlAt i
          · subst h1
            have h2ne : c₂ ≠ ctrlAt (i + 1) := by
              intro h2; subst h2; apply hne
              simp [ctrlAt, trace, Function.iterate_succ_apply', microStep]
            simp [h2ne]
          · simp [h1]
        · simp [hi1, CNF.eval]
    · -- Phase 3: cellUniq
      rw [CNF_eval_flatMap]
      intro i hi
      have hi_lt : i < 2 ^ B := List.mem_range.mp hi
      rw [CNF_eval_flatMap]
      intro j hj
      have hj_lt : j < 2 ^ B := List.mem_range.mp hj
      rw [eval_evalProgTmpl_true]
      intro ct hct
      simp only [cellUniqTmpl, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hct
      rcases hct with ⟨k, _, rfl | ⟨a₁, _, a₂, ⟨_, hne⟩, rfl⟩⟩
      · simp only [evalClauseTmpl, Clause.eval, List.any_eq_true, List.mem_map]
        refine ⟨evalLitTmpl B (natToBitsLSB B i) (List.replicate B false)
            (natToBitsLSB B j) (List.replicate B false)
            (spec.cellLitT k (((trace i).stk k)[j]?) .t .j true),
          ⟨spec.cellLitT k (((trace i).stk k)[j]?) .t .j true,
            ⟨((trace i).stk k)[j]?, spec.mem_cellVals k _, rfl⟩, rfl⟩, ?_⟩
        rw [spec.eval_cellLitT hB rfl hzeroB rfl hzeroB k _ .t .j true (by intro h; cases h),
          hα_cell _ _ j i hj_lt hi_lt]; simp
      · simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false,
          spec.eval_cellLitT hB rfl hzeroB rfl hzeroB k _ .t .j false (by intro h; cases h),
          hα_cell _ _ j i hj_lt hi_lt]
        by_cases h1 : a₁ = ((trace i).stk k)[j]?
        · subst h1; simp [Ne.symm hne]
        · simp [h1]
    · -- Phase 4: stackZero + stackStep + stackLast
      rw [CNF_eval_flatMap]
      intro i hi
      have hi_lt : i < 2 ^ B - 1 := List.mem_range.mp hi
      have hi1 : i + 1 < 2 ^ B := by omega
      have hsucc : ∀ k, (trace (i + 1)).stk k =
          applyStackOp (microStepOp spec.tm (ctrlAt i) k) ((trace i).stk k) := fun k => by
        simp [trace, Function.iterate_succ_apply', microStep, ctrlAt]
      rw [CNF_eval_append, CNF_eval_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · -- stackZero
        rw [eval_evalProgTmpl_true]
        intro ct hct
        simp only [stackZeroTmpl, List.mem_flatMap] at hct
        rcases hct with ⟨c, _, k, _, hmem⟩
        cases hop : microStepOp spec.tm c k with
        | noop => rw [hop] at hmem; simp at hmem
        | pop => rw [hop] at hmem; simp at hmem
        | push b =>
            rw [hop] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem
            simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
              List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
              spec.eval_cellLitT hB rfl rfl hzeroB hzeroB k _ .t1 .zero true (by intro h; cases h),
              hα_ctrl _ i (by omega), hα_cell _ _ 0 (i + 1) (by omega) hi1]
            by_cases hc : c = ctrlAt i
            · subst hc; simp [hsucc k, hop, applyStackOp]
            · simp [hc]
      · -- stackStep
        rw [CNF_eval_flatMap]
        intro j hj
        have hj_lt : j < 2 ^ B - 1 := List.mem_range.mp hj
        have hj1 : j + 1 < 2 ^ B := by omega
        rw [eval_evalProgTmpl_true]
        intro ct hct
        simp only [stackStepTmpl, List.mem_flatMap] at hct
        rcases hct with ⟨c, _, k, _, hmem⟩
        cases hop : microStepOp spec.tm c k with
        | noop =>
            rw [hop] at hmem; simp only [List.mem_map] at hmem
            rcases hmem with ⟨a, _, rfl⟩
            simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
              List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
              spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t .j false (by intro h; cases h),
              spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t1 .j true (by intro h; cases h),
              hα_ctrl _ i (by omega), hα_cell _ _ j i (by omega) (by omega),
              hα_cell _ _ j (i + 1) (by omega) hi1]
            by_cases hc : c = ctrlAt i
            · subst hc; by_cases ha : a = ((trace i).stk k)[j]? <;> simp [ha, hsucc k, hop, applyStackOp]
            · simp [hc]
        | push b =>
            rw [hop] at hmem; simp only [List.mem_map] at hmem
            rcases hmem with ⟨a, _, rfl⟩
            simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
              List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
              spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t .j false (by intro h; cases h),
              spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t1 .j1 true (by intro h; cases h),
              hα_ctrl _ i (by omega), hα_cell _ _ j i (by omega) (by omega),
              hα_cell _ _ (j + 1) (i + 1) hj1 hi1]
            by_cases hc : c = ctrlAt i
            · subst hc; by_cases ha : a = ((trace i).stk k)[j]? <;> simp [ha, hsucc k, hop, applyStackOp]
            · simp [hc]
        | pop =>
            rw [hop] at hmem; simp only [List.mem_map] at hmem
            rcases hmem with ⟨a, _, rfl⟩
            simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
              List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
              spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t .j1 false (by intro h; cases h),
              spec.eval_cellLitT hB rfl rfl rfl rfl k _ .t1 .j true (by intro h; cases h),
              hα_ctrl _ i (by omega), hα_cell _ _ (j + 1) i hj1 (by omega),
              hα_cell _ _ j (i + 1) (by omega) hi1]
            by_cases hc : c = ctrlAt i
            · subst hc
              by_cases ha : a = ((trace i).stk k)[j + 1]? <;>
                simp [ha, hsucc k, hop, applyStackOp, List.getElem?_tail]
            · simp [hc]
      · -- stackLast
        rw [eval_evalProgTmpl_true]
        intro ct hct
        simp only [stackLastTmpl, List.mem_flatMap] at hct
        rcases hct with ⟨c, _, k, _, hmem⟩
        cases hop : microStepOp spec.tm c k with
        | noop =>
            rw [hop] at hmem; simp only [List.mem_map] at hmem
            rcases hmem with ⟨a, _, rfl⟩
            simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
              List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
              spec.eval_cellLitT hB rfl rfl rfl hzeroB k _ .t .j false (by intro h; cases h),
              spec.eval_cellLitT hB rfl rfl rfl hzeroB k _ .t1 .j true (by intro h; cases h),
              hα_ctrl _ i (by omega), hα_cell _ _ (2 ^ B - 1) i (by omega) (by omega),
              hα_cell _ _ (2 ^ B - 1) (i + 1) (by omega) hi1]
            by_cases hc : c = ctrlAt i
            · subst hc; by_cases ha : a = ((trace i).stk k)[2 ^ B - 1]? <;> simp [ha, hsucc k, hop, applyStackOp]
            · simp [hc]
        | push b =>
            rw [hop] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem
            simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
              List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
              spec.eval_cellLitT hB rfl rfl rfl hzeroB k _ .t .j true (by intro h; cases h),
              hα_ctrl _ i (by omega), hα_cell _ _ (2 ^ B - 1) i (by omega) (by omega)]
            by_cases hc : c = ctrlAt i
            · subst hc
              have hlen_i := htrace_len i (by omega) k
              have hlen_s := htrace_len (i + 1) hi1 k
              rw [hsucc k, hop, applyStackOp, List.length_cons] at hlen_s
              have hnone : ((trace i).stk k)[2 ^ B - 1]? = none :=
                List.getElem?_eq_none (by omega)
              simp [hnone]
            · simp [hc]
        | pop =>
            rw [hop] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem
            simp only [evalClauseTmpl, Clause.eval, List.map_cons, List.map_nil, List.any_cons,
              List.any_nil, Bool.or_false, spec.eval_ctrlLitT rfl rfl,
              spec.eval_cellLitT hB rfl rfl rfl hzeroB k _ .t1 .j true (by intro h; cases h),
              hα_ctrl _ i (by omega), hα_cell _ _ (2 ^ B - 1) (i + 1) (by omega) hi1]
            by_cases hc : c = ctrlAt i
            · subst hc
              have hlen_i := htrace_len i (by omega) k
              simp only [hsucc k, hop, applyStackOp, List.getElem?_tail]
              have hnone : ((trace i).stk k)[2 ^ B - 1 + 1]? = none :=
                List.getElem?_eq_none (by omega)
              simp [hnone]
            · simp [hc]

end TableauSpec

end TruthMines.Core.Complexity.CookLevin
