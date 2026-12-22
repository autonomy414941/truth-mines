module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Log
public import TruthMines.PerfectCompletenessQPCP.UniformGateCompiler

/-!
# Polynomial-Time `TM2` Primitives for `compileGateNonAdaptive`

Develops composable polynomial-time `Turing.TM2` primitives (`FinStackTM2ComputableInPolyTime`,
which pairs Mathlib's `Turing.TM2ComputableInPolyTime` with `[∀ k, Fintype (tm.Γ k)]` on every
stack) used in `UniformCompilerTM.lean` to synthesize the gate-level non-adaptive compiler
`compileGateNonAdaptive` over `UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCompletenessQPCP

open scoped BigOperators
open Turing StateTransition

/-! ## 1. `EvalsToInTime`, Output-Length Polynomials, and Submachine Embedding for `FinTM2` -/

lemma poly_eval_mono (P : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) :
    P.eval m ≤ P.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

def evalsTo_seq {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    (h₁ : EvalsTo f a (some b)) (h₂ : EvalsTo f b c) : EvalsTo f a c :=
  EvalsTo.trans f a b c h₁ h₂

@[simp]
lemma flip_bind_none {σ : Type*} (f : σ → Option σ) :
    (flip bind f) (none : Option σ) = none := rfl

@[simp]
lemma flip_bind_some {σ : Type*} (f : σ → Option σ) (c : σ) :
    (flip bind f) (some c) = f c := rfl

lemma iterate_flip_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] (none : Option σ) = none := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, flip_bind_none, ih]

/-- Maximum number of `push` operations executed along any branch of a single `TM2.Stmt`. -/
def stmtMaxPush {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPush q
  | .peek _ _ q => stmtMaxPush q
  | .pop _ _ q => stmtMaxPush q
  | .load _ q => stmtMaxPush q
  | .branch _ q₁ q₂ => max (stmtMaxPush q₁) (stmtMaxPush q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [Turing.TM2.stepAux, stmtMaxPush]
      refine le_trans (ih v (Function.update S k' (f v :: S k'))) ?_
      by_cases hk : k = k'
      · subst hk; simp [Function.update]; omega
      · simp only [Function.update_of_ne hk]; omega
  | peek k' f q ih =>
      simpa only [Turing.TM2.stepAux, stmtMaxPush] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [Turing.TM2.stepAux, stmtMaxPush]
      refine le_trans (ih (f v (S k').head?) (Function.update S k' (S k').tail)) ?_
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail]; omega
      · simp [Function.update, hk]
  | load a q ih =>
      simpa only [Turing.TM2.stepAux, stmtMaxPush] using ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      cases hfv : f v <;> simp only [Turing.TM2.stepAux, stmtMaxPush, hfv, cond]
      · exact le_trans (ih₂ v S) (by omega)
      · exact le_trans (ih₁ v S) (by omega)
  | goto _ => simp [Turing.TM2.stepAux, stmtMaxPush]
  | halt => simp [Turing.TM2.stepAux, stmtMaxPush]

/-- Maximum stack pushes in one transition step of `tm : FinTM2`. -/
def tmMaxPush (tm : FinTM2) : ℕ :=
  @Finset.sup ℕ tm.Λ _ _ (@Finset.univ tm.Λ tm.ΛFin) fun l : tm.Λ => stmtMaxPush (tm.m l)

lemma stmtMaxPush_le_tmMaxPush (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPush (tm.m l) ≤ tmMaxPush tm :=
  @Finset.le_sup ℕ tm.Λ _ _ (@Finset.univ tm.Λ tm.ΛFin)
    (fun l : tm.Λ => stmtMaxPush (tm.m l)) l (@Finset.mem_univ tm.Λ tm.ΛFin l)

lemma iterate_step_stk_length_le (tm : FinTM2) :
    ∀ (n : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[n] (some c) = some c' →
      ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + n * tmMaxPush tm
  | 0, c, c', h, k => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp
  | n + 1, c, c', h, k => by
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      rcases hc : c.l with _ | l
      · have hstep : tm.step c = none := by
          cases c; simp at hc; subst hc; rfl
        rw [hstep, iterate_flip_bind_none] at h
        cases h
      · have hstep : tm.step c = some (Turing.TM2.stepAux (tm.m l) c.var c.stk) := by
          cases c; simp at hc; subst hc; rfl
        rw [hstep] at h
        have ih := iterate_step_stk_length_le tm n _ c' h k
        have h1 := stepAux_stk_length_le (tm.m l) c.var c.stk k
        have h2 := stmtMaxPush_le_tmMaxPush tm l
        calc
          (c'.stk k).length
              ≤ ((Turing.TM2.stepAux (tm.m l) c.var c.stk).stk k).length + n * tmMaxPush tm := ih
          _ ≤ ((c.stk k).length + tmMaxPush tm) + n * tmMaxPush tm := by omega
          _ = (c.stk k).length + (n + 1) * tmMaxPush tm := by ring

/-- Polynomial bounding `(eb (f a)).length` in terms of `(ea a).length` for any
`hf : TM2ComputableInPolyTime ea eb f`. -/
noncomputable def outLenPoly {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (hf : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (tmMaxPush hf.tm) * hf.time

lemma tm2ComputableInPolyTime_output_length_le
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ (outLenPoly hf).eval (ea a).length := by
  have hout := hf.outputsFun a
  have hstk := iterate_step_stk_length_le hf.tm hout.steps
    (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a)))
    (haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a))))
    hout.evals_in_steps hf.tm.k₁
  have hhalt : ((haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk hf.tm.k₁).length =
      (eb (f a)).length := by
    simp [haltList]
  have hinit : ((initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk hf.tm.k₁).length ≤
      (ea a).length := by
    let _ := hf.tm.kDecidableEq
    by_cases hk : hf.tm.k₁ = hf.tm.k₀
    · rw [hk]; simp [initList]
    · simp [initList, hk]
  have hsteps : hout.steps ≤ hf.time.eval (ea a).length := hout.steps_le_m
  rw [hhalt] at hstk
  simp only [outLenPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  calc
    (eb (f a)).length
        ≤ ((initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk hf.tm.k₁).length +
            hout.steps * tmMaxPush hf.tm := hstk
    _ ≤ (ea a).length + (hf.time.eval (ea a).length) * tmMaxPush hf.tm :=
        Nat.add_le_add hinit (Nat.mul_le_mul_right _ hsteps)
    _ = (ea a).length + tmMaxPush hf.tm * hf.time.eval (ea a).length := by ring

/-! ## 2. Dependent Stack Sum (`sumΓ`, `sumStk`) and Submachine Simulation -/

@[simp]
lemma initList_stk_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk tm.k₀ = s := by
  simp [initList]

@[simp]
lemma initList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₀)) {k : tm.K} (h : k ≠ tm.k₀) :
    (initList tm s).stk k = [] := by
  simp [initList, h]

@[simp]
lemma haltList_stk_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

@[simp]
lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (h : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  simp [haltList, h]

/-- Reducible sum alphabet across `K₁ ⊕ K₂` so `(sumΓ Γ₁ Γ₂) (Sum.inl k)` is definitionally `Γ₁ k`
at `implicit` transparency. -/
abbrev sumΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) : K₁ ⊕ K₂ → Type
  | Sum.inl k => Γ₁ k
  | Sum.inr k => Γ₂ k

/-- Dependent stack-collection combination across `K₁ ⊕ K₂`. -/
def sumStk {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) :
    ∀ k : K₁ ⊕ K₂, List (sumΓ Γ₁ Γ₂ k)
  | Sum.inl k => S₁ k
  | Sum.inr k => S₂ k

@[simp]
lemma sumStk_inl {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₁) :
    sumStk S₁ S₂ (Sum.inl k) = S₁ k := rfl

@[simp]
lemma sumStk_inr {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₂) :
    sumStk S₁ S₂ (Sum.inr k) = S₂ k := rfl

@[simp]
lemma sumStk_update_inl {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₁) (v : List (Γ₁ k)) :
    Function.update (sumStk S₁ S₂) (Sum.inl k) v = sumStk (Function.update S₁ k v) S₂ := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [Function.update]
      · simp [Function.update, h]
  | inr k' => simp [Function.update]

@[simp]
lemma sumStk_update_inr {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₂) (v : List (Γ₂ k)) :
    Function.update (sumStk S₁ S₂) (Sum.inr k) v = sumStk S₁ (Function.update S₂ k v) := by
  funext x
  cases x with
  | inl k' => simp [Function.update]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [Function.update]
      · simp [Function.update, h]

/-- Lift a `TM2.Stmt` on `(K₁, Γ₁, Λ₁, σ₁)` to `(K₁ ⊕ K₂, sumΓ Γ₁ Γ₂, Λ, σ₁ × σ₂)`,
redirecting `halt` to `goto (fun _ => doneΛ)`. -/
def embedStmtL {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    {Λ₁ Λ σ₁ σ₂ : Type} (injΛ : Λ₁ → Λ) (doneΛ : Λ) :
    Turing.TM2.Stmt Γ₁ Λ₁ σ₁ → Turing.TM2.Stmt (sumΓ Γ₁ Γ₂) Λ (σ₁ × σ₂)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (embedStmtL injΛ doneΛ q)
  | .peek k f q => .peek (Sum.inl k) (fun v x => (f v.1 x, v.2)) (embedStmtL injΛ doneΛ q)
  | .pop k f q => .pop (Sum.inl k) (fun v x => (f v.1 x, v.2)) (embedStmtL injΛ doneΛ q)
  | .load a q => .load (fun v => (a v.1, v.2)) (embedStmtL injΛ doneΛ q)
  | .branch f q₁ q₂ =>
      .branch (fun v => f v.1) (embedStmtL injΛ doneΛ q₁) (embedStmtL injΛ doneΛ q₂)
  | .goto f => .goto (fun v => injΛ (f v.1))
  | .halt => .goto (fun _ => doneΛ)

lemma stepAux_embedStmtL {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ σ₁ σ₂ : Type}
    (injΛ : Λ₁ → Λ) (doneΛ : Λ) (q : Turing.TM2.Stmt Γ₁ Λ₁ σ₁)
    (v₁ : σ₁) (v₂ : σ₂) (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) :
    Turing.TM2.stepAux (embedStmtL injΛ doneΛ q) (v₁, v₂) (sumStk S₁ S₂) =
      { l := Option.casesOn (Turing.TM2.stepAux q v₁ S₁).l (some doneΛ) (fun l' => some (injΛ l'))
        var := ((Turing.TM2.stepAux q v₁ S₁).var, v₂)
        stk := sumStk (Turing.TM2.stepAux q v₁ S₁).stk S₂ } := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      dsimp only [embedStmtL, Turing.TM2.stepAux]
      rw [sumStk_inl, sumStk_update_inl]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      dsimp only [embedStmtL, Turing.TM2.stepAux]
      rw [sumStk_inl]
      exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      dsimp only [embedStmtL, Turing.TM2.stepAux]
      rw [sumStk_inl, sumStk_update_inl]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load a q ih =>
      dsimp only [embedStmtL, Turing.TM2.stepAux]
      exact ih (a v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      dsimp only [embedStmtL, Turing.TM2.stepAux]
      cases f v₁ <;> [exact ih₂ v₁ S₁; exact ih₁ v₁ S₁]
  | goto _ => rfl
  | halt => rfl

/-- Lift a `TM2.Stmt` on `(K₂, Γ₂, Λ₂, σ₂)` to `(K₁ ⊕ K₂, sumΓ Γ₁ Γ₂, Λ, σ₁ × σ₂)`,
redirecting `halt` to `goto (fun _ => doneΛ)`. -/
def embedStmtR {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    {Λ₂ Λ σ₁ σ₂ : Type} (injΛ : Λ₂ → Λ) (doneΛ : Λ) :
    Turing.TM2.Stmt Γ₂ Λ₂ σ₂ → Turing.TM2.Stmt (sumΓ Γ₁ Γ₂) Λ (σ₁ × σ₂)
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (embedStmtR injΛ doneΛ q)
  | .peek k f q => .peek (Sum.inr k) (fun v x => (v.1, f v.2 x)) (embedStmtR injΛ doneΛ q)
  | .pop k f q => .pop (Sum.inr k) (fun v x => (v.1, f v.2 x)) (embedStmtR injΛ doneΛ q)
  | .load a q => .load (fun v => (v.1, a v.2)) (embedStmtR injΛ doneΛ q)
  | .branch f q₁ q₂ =>
      .branch (fun v => f v.2) (embedStmtR injΛ doneΛ q₁) (embedStmtR injΛ doneΛ q₂)
  | .goto f => .goto (fun v => injΛ (f v.2))
  | .halt => .goto (fun _ => doneΛ)

lemma stepAux_embedStmtR {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₂ Λ σ₁ σ₂ : Type}
    (injΛ : Λ₂ → Λ) (doneΛ : Λ) (q : Turing.TM2.Stmt Γ₂ Λ₂ σ₂)
    (v₁ : σ₁) (v₂ : σ₂) (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) :
    Turing.TM2.stepAux (embedStmtR injΛ doneΛ q) (v₁, v₂) (sumStk S₁ S₂) =
      { l := Option.casesOn (Turing.TM2.stepAux q v₂ S₂).l (some doneΛ) (fun l' => some (injΛ l'))
        var := (v₁, (Turing.TM2.stepAux q v₂ S₂).var)
        stk := sumStk S₁ (Turing.TM2.stepAux q v₂ S₂).stk } := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      dsimp only [embedStmtR, Turing.TM2.stepAux]
      rw [sumStk_inr, sumStk_update_inr]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      dsimp only [embedStmtR, Turing.TM2.stepAux]
      rw [sumStk_inr]
      exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      dsimp only [embedStmtR, Turing.TM2.stepAux]
      rw [sumStk_inr, sumStk_update_inr]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load a q ih =>
      dsimp only [embedStmtR, Turing.TM2.stepAux]
      exact ih (a v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      dsimp only [embedStmtR, Turing.TM2.stepAux]
      cases f v₂ <;> [exact ih₂ v₂ S₂; exact ih₁ v₂ S₂]
  | goto _ => rfl
  | halt => rfl

lemma evalsTo_embedStmtR (sub : FinTM2)
    {K₁ : Type} [DecidableEq K₁] {Γ₁ : K₁ → Type} {Λ σ₁ : Type}
    (M : Λ → Turing.TM2.Stmt (sumΓ Γ₁ sub.Γ) Λ (σ₁ × sub.σ))
    (injΛ : sub.Λ → Λ) (doneΛ : Λ)
    (hM : ∀ l : sub.Λ, M (injΛ l) = embedStmtR injΛ doneΛ (sub.m l)) :
    ∀ (n : ℕ) (c c_end : Turing.TM2.Cfg sub.Γ sub.Λ sub.σ) (v₁ : σ₁) (S₁ : ∀ k, List (Γ₁ k)),
      c_end.l = none →
      (flip bind (Turing.TM2.step sub.m))^[n] (some c) = some c_end →
      (flip bind (Turing.TM2.step M))^[n]
        (some { l := Option.casesOn c.l (some doneΛ) (fun l => some (injΛ l))
                var := (v₁, c.var)
                stk := sumStk S₁ c.stk }) =
      some { l := some doneΛ, var := (v₁, c_end.var), stk := sumStk S₁ c_end.stk }
  | 0, c, c_end, v₁, S₁, hend, h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp [hend]
  | n + 1, ⟨none, v₂, S₂⟩, c_end, v₁, S₁, _, h => by
      let _ := sub.kDecidableEq
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      have hnone : Turing.TM2.step sub.m ⟨none, v₂, S₂⟩ = none := rfl
      rw [hnone, iterate_flip_bind_none] at h
      cases h
  | n + 1, ⟨some l, v₂, S₂⟩, c_end, v₁, S₁, hend, h => by
      let _ := sub.kDecidableEq
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      have hstep : Turing.TM2.step sub.m ⟨some l, v₂, S₂⟩ =
          some (Turing.TM2.stepAux (sub.m l) v₂ S₂) := rfl
      rw [hstep] at h
      rw [Function.iterate_succ_apply, flip_bind_some]
      dsimp only [Turing.TM2.step]
      rw [hM l, stepAux_embedStmtR injΛ doneΛ (sub.m l) v₁ v₂ S₁ S₂]
      exact evalsTo_embedStmtR sub M injΛ doneΛ hM n _ c_end v₁ S₁ hend h

/-! ## 3. Reusable Reversing Stack-Transfer Loop & General `compComputableInPolyTime` -/

/-- Generic 1-pass stack-pop-and-mapped-push loop statement transferring `k_src` onto `k_dst`
in reverse order using an `Option (Γ k_dst)` scratch slot in `σ`. -/
def revTransferStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_src k_dst : K) (mapFn : Γ k_src → Γ k_dst) (dflt : Γ k_dst)
    (getOpt : σ → Option (Γ k_dst)) (setOpt : σ → Option (Γ k_dst) → σ)
    (lbl nextLbl : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  .pop k_src (fun v x => setOpt v (x.map mapFn))
    (.branch (fun v => (getOpt v).isSome)
      (.push k_dst (fun v => (getOpt v).getD dflt)
        (.load (fun v => setOpt v none) (.goto fun _ => lbl)))
      (.load (fun v => setOpt v none) (.goto fun _ => nextLbl)))

lemma revTransfer_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ)
    (k_src k_dst : K) (hne : k_src ≠ k_dst)
    (mapFn : Γ k_src → Γ k_dst) (dflt : Γ k_dst)
    (getOpt : σ → Option (Γ k_dst)) (setOpt : σ → Option (Γ k_dst) → σ)
    (hget_set : ∀ v o, getOpt (setOpt v o) = o)
    (hset_set : ∀ v o₁ o₂, setOpt (setOpt v o₁) o₂ = setOpt v o₂)
    (hset_get : ∀ v, setOpt v (getOpt v) = v)
    (lbl nextLbl : Λ)
    (hM : M lbl = revTransferStmt k_src k_dst mapFn dflt getOpt setOpt lbl nextLbl) :
    ∀ (xs : List (Γ k_src)) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_src = xs →
      (flip bind (Turing.TM2.step M))^[xs.length + 1] (some ⟨some lbl, v, S⟩) =
        some ⟨some nextLbl, v,
          Function.update (Function.update S k_src []) k_dst
            ((xs.map mapFn).reverse ++ S k_dst)⟩
  | [], v, S, hv0, hS => by
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
        Turing.TM2.step, hM, revTransferStmt, Turing.TM2.stepAux, hS, List.head?_nil,
        Option.map_none, List.tail_nil, hget_set, Option.isSome_none, cond, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      rw [hv_eq]
      congr 2
      funext k
      by_cases hkd : k = k_dst
      · subst hkd
        have hne' : k ≠ k_src := hne.symm
        simp [Function.update, hne']
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd]
        · simp [Function.update, hkd, hks]
  | x :: rest, v, S, hv0, hS => by
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega]
      rw [Function.iterate_succ_apply, flip_bind_some]
      simp only [Turing.TM2.step, hM, revTransferStmt, Turing.TM2.stepAux, hS,
        List.head?_cons, Option.map_some, List.tail_cons, hget_set, Option.isSome_some,
        cond, Option.getD_some, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      have hdst_unch : Function.update S k_src rest k_dst = S k_dst :=
        Function.update_of_ne hne.symm ..
      rw [hv_eq, hdst_unch]
      let S' := Function.update (Function.update S k_src rest) k_dst (mapFn x :: S k_dst)
      have hS'_src : S' k_src = rest := by
        dsimp [S']; rw [Function.update_of_ne hne, Function.update_self]
      have hS'_dst : S' k_dst = mapFn x :: S k_dst := Function.update_self ..
      change (flip bind (Turing.TM2.step M))^[rest.length + 1] (some ⟨some lbl, v, S'⟩) = _
      rw [revTransfer_evals M k_src k_dst hne mapFn dflt getOpt setOpt
        hget_set hset_set hset_get lbl nextLbl hM rest v S' hv0 hS'_src]
      congr 2
      funext k
      by_cases hkd : k = k_dst
      · subst hkd
        simp only [Function.update_self, hS'_dst, List.map_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append]
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd]
        · simp [S', Function.update, hkd, hks]

def compProg {βΓ : Type} [Inhabited βΓ]
    (tm₁ tm₂ : FinTM2) (out₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (in₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    (tm₁.Λ ⊕ Bool ⊕ tm₂.Λ ⊕ Unit) →
      Turing.TM2.Stmt (sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ)
        (tm₁.Λ ⊕ Bool ⊕ tm₂.Λ ⊕ Unit) ((tm₁.σ × Option βΓ) × tm₂.σ)
  | Sum.inl l₁ =>
      embedStmtL (Γ₂ := tm₂.Γ) (σ₂ := tm₂.σ) id (Sum.inr (Sum.inl false))
        (embedStmtL (Γ₂ := fun _ : Unit => βΓ) (σ₂ := Option βΓ) Sum.inl
          (Sum.inr (Sum.inl false)) (tm₁.m l₁))
  | Sum.inr (Sum.inl false) =>
      revTransferStmt
        (Γ := sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ)
        (Sum.inl (Sum.inl tm₁.k₁)) (Sum.inl (Sum.inr ())) out₁.toFun (default : βΓ)
        (fun v => v.1.2) (fun v o => ((v.1.1, o), v.2))
        (Sum.inr (Sum.inl false)) (Sum.inr (Sum.inl true))
  | Sum.inr (Sum.inl true) =>
      revTransferStmt
        (Γ := sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ)
        (Sum.inl (Sum.inr ())) (Sum.inr tm₂.k₀) in₂.invFun (in₂.invFun (default : βΓ))
        (fun v => v.1.2.map in₂.invFun)
        (fun v o => ((v.1.1, o.map in₂.toFun), v.2))
        (Sum.inr (Sum.inl true)) (Sum.inr (Sum.inr (Sum.inl tm₂.main)))
  | Sum.inr (Sum.inr (Sum.inl l₂)) =>
      embedStmtR (Γ₁ := sumΓ tm₁.Γ (fun _ : Unit => βΓ)) (σ₁ := tm₁.σ × Option βΓ)
        (fun l => Sum.inr (Sum.inr (Sum.inl l))) (Sum.inr (Sum.inr (Sum.inr ()))) (tm₂.m l₂)
  | Sum.inr (Sum.inr (Sum.inr ())) => .halt

abbrev compFinTM2 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    (tm₁ tm₂ : FinTM2) (out₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (in₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) : FinTM2 :=
  letI : DecidableEq tm₁.K := tm₁.kDecidableEq
  letI : Fintype tm₁.K := tm₁.kFin
  letI : Fintype tm₁.Λ := tm₁.ΛFin
  letI : Fintype tm₁.σ := tm₁.σFin
  letI : DecidableEq tm₂.K := tm₂.kDecidableEq
  letI : Fintype tm₂.K := tm₂.kFin
  letI : Fintype tm₂.Λ := tm₂.ΛFin
  letI : Fintype tm₂.σ := tm₂.σFin
  let Γ_all : ((tm₁.K ⊕ Unit) ⊕ tm₂.K) → Type :=
    sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ
  letI : Fintype (Γ_all (Sum.inl (Sum.inl tm₁.k₀))) := tm₁.Γk₀Fin
  { K := (tm₁.K ⊕ Unit) ⊕ tm₂.K
    k₀ := Sum.inl (Sum.inl tm₁.k₀)
    k₁ := Sum.inr tm₂.k₁
    Γ := Γ_all
    Λ := tm₁.Λ ⊕ Bool ⊕ tm₂.Λ ⊕ Unit
    main := Sum.inl tm₁.main
    σ := (tm₁.σ × Option βΓ) × tm₂.σ
    initialState := ((tm₁.initialState, none), tm₂.initialState)
    m := compProg tm₁ tm₂ out₁ in₂ }

/-- General polynomial-time composition of any two `TM2ComputableInPolyTime` functions across a
finite intermediate alphabet `βΓ`. -/
noncomputable def compComputableInPolyTime
    {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) where
  tm := compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hg.outputAlphabet
  time := hf.time + (Polynomial.C 2 * outLenPoly hf + Polynomial.C 3) +
    hg.time.comp (outLenPoly hf)
  outputsFun a := by
    let _ : DecidableEq hf.tm.K := hf.tm.kDecidableEq
    let _ : DecidableEq hg.tm.K := hg.tm.kDecidableEq
    have out1 := hf.outputsFun a
    have out2 := hg.outputsFun (f a)
    let in1 : List (hf.tm.Γ hf.tm.k₀) := List.map hf.inputAlphabet.invFun (ea a)
    let midB : List βΓ := eb (f a)
    let mid1 : List (hf.tm.Γ hf.tm.k₁) := List.map hf.outputAlphabet.invFun midB
    let mid2 : List (hg.tm.Γ hg.tm.k₀) := List.map hg.inputAlphabet.invFun midB
    let outG : List (hg.tm.Γ hg.tm.k₁) := List.map hg.outputAlphabet.invFun (ec (g (f a)))
    let lbl2a : hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ ⊕ Unit := Sum.inr (Sum.inl false)
    let lbl2b : hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ ⊕ Unit := Sum.inr (Sum.inl true)
    let lblDone : hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ ⊕ Unit := Sum.inr (Sum.inr (Sum.inr ()))
    let emptyBuf : ∀ _ : Unit, List βΓ := fun _ => []
    let emptyG : ∀ k : hg.tm.K, List (hg.tm.Γ k) := fun _ => []
    let prog := compProg hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet
    have hinit_stk :
        (initList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1).stk =
          sumStk (sumStk (initList hf.tm in1).stk emptyBuf) emptyG := by
      funext k
      rcases k with (k₁ | _) | k₂
      · by_cases hk : k₁ = hf.tm.k₀
        · subst hk
          have h1 := initList_stk_eq
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk]
        · have hne : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠
              Sum.inl (Sum.inl hf.tm.k₀) := by simp [hk]
          have h1 := initList_stk_ne
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1 hne
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk, initList_stk_ne hf.tm in1 hk]
      · have hne : (Sum.inl (Sum.inr ()) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠
            Sum.inl (Sum.inl hf.tm.k₀) := by simp
        exact initList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1 hne
      · have hne : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠
            Sum.inl (Sum.inl hf.tm.k₀) := by simp
        exact initList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1 hne
    -- Phase 1: direct `k`-step induction tracking `hf.tm` on active configurations!
    have hsim1 : ∀ (k : ℕ) (ck : Turing.TM2.Cfg hf.tm.Γ hf.tm.Λ hf.tm.σ),
        (flip bind (Turing.TM2.step hf.tm.m))^[k] (some (initList hf.tm in1)) = some ck →
        (flip bind (Turing.TM2.step prog))^[k]
          (some { l := some (Sum.inl hf.tm.main)
                  var := ((hf.tm.initialState, none), hg.tm.initialState)
                  stk := sumStk (sumStk (initList hf.tm in1).stk emptyBuf) emptyG }) =
        some { l := Option.casesOn ck.l (some lbl2a) (fun l₁ => some (Sum.inl l₁))
               var := ((ck.var, none), hg.tm.initialState)
               stk := sumStk (sumStk ck.stk emptyBuf) emptyG } := by
      intro k
      induction k with
      | zero =>
          intro ck h0
          rw [Function.iterate_zero_apply] at h0
          injection h0 with h0'
          rw [← h0']; rfl
      | succ m ih =>
          intro ck hsucc
          rw [Nat.add_comm m 1, Function.iterate_add_apply] at hsucc
          rcases hfm : (flip bind (Turing.TM2.step hf.tm.m))^[m] (some (initList hf.tm in1))
              with _ | ⟨_ | lm, vm, Sm⟩
          · rw [hfm, Function.iterate_one, flip_bind_none] at hsucc; cases hsucc
          · rw [hfm, Function.iterate_one, flip_bind_some] at hsucc
            cases hsucc
          · have ihm := ih ⟨some lm, vm, Sm⟩ hfm
            rw [Nat.add_comm m 1, Function.iterate_add_apply, ihm,
              Function.iterate_one, flip_bind_some]
            rw [hfm, Function.iterate_one, flip_bind_some] at hsucc
            dsimp only [Turing.TM2.step] at hsucc ⊢
            injection hsucc with hck
            dsimp only [prog, compProg, lbl2a]
            rw [stepAux_embedStmtL (Γ₂ := hg.tm.Γ) (σ₂ := hg.tm.σ) id
                  (Sum.inr (Sum.inl false)) _
                  (vm, none) hg.tm.initialState (sumStk Sm emptyBuf) emptyG,
                stepAux_embedStmtL (Γ₂ := fun _ : Unit => βΓ) (σ₂ := Option βΓ) Sum.inl
                  (Sum.inr (Sum.inl false)) (hf.tm.m lm) vm none Sm emptyBuf,
                hck]
            cases ck.l <;> rfl
    have hp1 := hsim1 out1.steps (haltList hf.tm mid1) out1.evals_in_steps
    have hp1_pre := congrArg
      (fun S => (flip bind (Turing.TM2.step prog))^[out1.steps]
        (some { l := some (Sum.inl hf.tm.main)
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := S }))
      hinit_stk
    let hp1' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        (initList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1)
        (some { l := some lbl2a
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := sumStk (sumStk (haltList hf.tm mid1).stk emptyBuf) emptyG }) :=
      ⟨out1.steps, hp1_pre.trans hp1⟩
    -- Phase 2a: transfer `Sum.inl (Sum.inl hf.tm.k₁)` -> `Sum.inl (Sum.inr ())`.
    let k_f1 : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K := Sum.inl (Sum.inl hf.tm.k₁)
    let k_buf : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K := Sum.inl (Sum.inr ())
    let k_g0 : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K := Sum.inr hg.tm.k₀
    let S_p1 := sumStk (sumStk (haltList hf.tm mid1).stk emptyBuf) emptyG
    have hp2a := revTransfer_evals prog k_f1 k_buf (by simp [k_f1, k_buf])
      hf.outputAlphabet.toFun (default : βΓ) (fun v => v.1.2) (fun v o => ((v.1.1, o), v.2))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl) lbl2a lbl2b rfl
      mid1 ((hf.tm.initialState, none), hg.tm.initialState) S_p1 rfl
      (by simp [S_p1, k_f1])
    have hmid1_map : mid1.map hf.outputAlphabet.toFun = midB := by
      simp [mid1, List.map_map, Function.comp_def]
    have hbuf0 : S_p1 k_buf = [] := rfl
    rw [hbuf0, List.append_nil, hmid1_map, show mid1.length = midB.length by simp [mid1]] at hp2a
    let hp2a' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some lbl2a
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := S_p1 }
        (some { l := some lbl2b
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := Function.update (Function.update S_p1 k_f1 []) k_buf midB.reverse }) :=
      ⟨midB.length + 1, hp2a⟩
    -- Phase 2b: transfer `k_buf` -> `k_g0`.
    let S_p2a := Function.update (Function.update S_p1 k_f1 []) k_buf midB.reverse
    have hp2b := revTransfer_evals prog k_buf k_g0 (by simp [k_buf, k_g0])
      hg.inputAlphabet.invFun (hg.inputAlphabet.invFun (default : βΓ))
      (fun v => v.1.2.map hg.inputAlphabet.invFun)
      (fun v o => ((v.1.1, o.map hg.inputAlphabet.toFun), v.2))
      (fun _ o => by cases o <;> simp)
      (fun _ _ _ => rfl)
      (fun ⟨⟨_, o⟩, _⟩ => by cases o <;> simp)
      lbl2b (Sum.inr (Sum.inr (Sum.inl hg.tm.main))) rfl
      midB.reverse ((hf.tm.initialState, none), hg.tm.initialState) S_p2a rfl
      (Function.update_self ..)
    have hg0_empty : S_p2a k_g0 = [] := by
      dsimp [S_p2a, S_p1, k_g0, k_buf, k_f1, emptyG]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
    have hrev_map : (midB.reverse.map hg.inputAlphabet.invFun).reverse = mid2 := by
      rw [← List.map_reverse, List.reverse_reverse]
    rw [hg0_empty, List.append_nil, List.length_reverse, hrev_map] at hp2b
    let emptyL : ∀ k : hf.tm.K ⊕ Unit, List (sumΓ hf.tm.Γ (fun _ => βΓ) k) := fun _ => []
    have hstk_p2b : Function.update (Function.update S_p2a k_buf []) k_g0 mid2 =
        sumStk emptyL (initList hg.tm mid2).stk := by
      funext k
      rcases k with (k₁ | _) | k₂
      · by_cases hk1 : k₁ = hf.tm.k₁
        · subst hk1; dsimp [S_p2a, k_g0, k_buf, k_f1, emptyL]; simp [Function.update]
        · dsimp [S_p2a, S_p1, k_g0, k_buf, k_f1, emptyL]
          have h1 : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₀ := by simp
          have h2 : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inr ()) := by simp
          have h3 : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inl hf.tm.k₁) := by simp [hk1]
          simp [Function.update, h1, h2, h3, haltList_stk_ne hf.tm mid1 hk1]
      · dsimp [S_p2a, k_g0, k_buf, emptyL]; simp [Function.update]
      · by_cases hk2 : k₂ = hg.tm.k₀
        · subst hk2; simp [k_g0, Function.update]
        · dsimp [S_p2a, S_p1, k_g0, k_buf, k_f1, emptyG]
          have h1 : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₀ := by simp [hk2]
          have h2 : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inr ()) := by simp
          have h3 : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inl hf.tm.k₁) := by simp
          simp [Function.update, h1, h2, h3, initList_stk_ne hg.tm mid2 hk2]
    rw [hstk_p2b] at hp2b
    let hp2b' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some lbl2b
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := S_p2a }
        (some { l := some (Sum.inr (Sum.inr (Sum.inl hg.tm.main)))
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := sumStk emptyL (initList hg.tm mid2).stk }) :=
      ⟨midB.length + 1, hp2b⟩
    -- Phase 3: simulate `hg.tm` via `evalsTo_embedStmtR`, plus 1 final halt step!
    have hp3 := evalsTo_embedStmtR hg.tm prog (fun l => Sum.inr (Sum.inr (Sum.inl l))) lblDone
      (fun _ => rfl) out2.steps (initList hg.tm mid2) (haltList hg.tm outG)
      (hf.tm.initialState, none) emptyL rfl out2.evals_in_steps
    have hhalt_stk : sumStk emptyL (haltList hg.tm outG).stk =
        (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG).stk := by
      funext k
      rcases k with (k₁ | _) | k₂
      · have hne : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₁ := by simp
        exact (haltList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG hne).symm
      · have hne : (Sum.inl (Sum.inr ()) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₁ := by simp
        exact (haltList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG hne).symm
      · by_cases hk : k₂ = hg.tm.k₁
        · subst hk
          have h1 := haltList_stk_eq
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk]
        · have hne : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₁ := by simp [hk]
          have h1 := haltList_stk_ne
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG hne
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk, haltList_stk_ne hg.tm outG hk]
    rw [hhalt_stk] at hp3
    let hp3' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some (Sum.inr (Sum.inr (Sum.inl hg.tm.main)))
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := sumStk emptyL (initList hg.tm mid2).stk }
        (some { l := some lblDone
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG).stk }) :=
      ⟨out2.steps, hp3⟩
    let hp4' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some lblDone
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG).stk }
        (some (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG)) :=
      ⟨1, rfl⟩
    let evAll := evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq hp1' hp2a') hp2b') hp3') hp4'
    have hmid_le : midB.length ≤ (outLenPoly hf).eval (ea a).length :=
      tm2ComputableInPolyTime_output_length_le hf a
    have hs1 : out1.steps ≤ hf.time.eval (ea a).length := out1.steps_le_m
    have hs2 : out2.steps ≤ hg.time.eval midB.length := out2.steps_le_m
    have hs2' : out2.steps ≤ (hg.time.comp (outLenPoly hf)).eval (ea a).length := by
      rw [Polynomial.eval_comp]
      exact le_trans hs2 (poly_eval_mono hg.time hmid_le)
    refine ⟨evAll, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [evAll, evalsTo_seq, EvalsTo.trans, hp1', hp2a', hp2b', hp3', hp4']
    omega

/-! ## 4. Generic Symbol-Mapping `FinTM2` and Balanced-Tree Working Alphabet `TreeSym` -/

instance : Inhabited CircuitSym := ⟨.sep⟩

inductive MapStk : Type
  | s0 | s1 | s2
  deriving DecidableEq

instance : Fintype MapStk where
  elems := {.s0, .s1, .s2}
  complete x := by cases x <;> simp

abbrev mapStkΓ (αΓ βΓ : Type) : MapStk → Type
  | .s0 => αΓ
  | .s1 => βΓ
  | .s2 => βΓ

def mapListProg {αΓ βΓ : Type} [Inhabited βΓ] (g : αΓ → βΓ) :
    MapStk → Turing.TM2.Stmt (mapStkΓ αΓ βΓ) MapStk (Option βΓ)
  | .s0 => revTransferStmt (Γ := mapStkΓ αΓ βΓ) .s0 .s1 g (default : βΓ) id (fun _ o => o) .s0 .s1
  | .s1 => revTransferStmt (Γ := mapStkΓ αΓ βΓ) .s1 .s2 id (default : βΓ) id (fun _ o => o) .s1 .s2
  | .s2 => .halt

abbrev mapListFinTM2 {αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited βΓ]
    (g : αΓ → βΓ) : FinTM2 where
  K := MapStk
  k₀ := .s0
  k₁ := .s2
  Γ := mapStkΓ αΓ βΓ
  Λ := MapStk
  main := .s0
  σ := Option βΓ
  initialState := none
  Γk₀Fin := ‹Fintype αΓ›
  m := mapListProg g

/-- Linear-time `FinTM2` (with finite stack alphabets on all stacks) computing `List.map g`
for any symbol map `g : αΓ → βΓ` between finite alphabets. -/
noncomputable def mapListComputableInPolyTime
    {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    (g : αΓ → βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.map g) where
  tm := mapListFinTM2 g
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun xs := by
    let prog := mapListProg g
    let in0 : List αΓ := List.map (Equiv.refl αΓ).invFun xs
    let out0 : List βΓ := List.map (Equiv.refl βΓ).invFun (xs.map g)
    have hin0 : in0 = xs := List.map_id xs
    have hout0 : out0 = xs.map g := List.map_id (xs.map g)
    have h0_stk : (initList (mapListFinTM2 g) in0).stk .s0 = xs := by
      have h1 := initList_stk_eq (mapListFinTM2 g) in0
      dsimp only [mapListFinTM2] at h1
      exact h1.trans hin0
    have hp1 := revTransfer_evals prog .s0 .s1 (by decide) g (default : βΓ) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .s0 .s1 rfl
      xs none (initList (mapListFinTM2 g) in0).stk rfl h0_stk
    have h1_empty : (initList (mapListFinTM2 g) in0).stk .s1 = [] := rfl
    rw [h1_empty, List.append_nil] at hp1
    let S1 := Function.update (Function.update (initList (mapListFinTM2 g) in0).stk .s0 []) .s1
      (xs.map g).reverse
    have hp2 := revTransfer_evals prog .s1 .s2 (by decide) id (default : βΓ) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .s1 .s2 rfl
      (xs.map g).reverse none S1 rfl (Function.update_self ..)
    have h2_empty : S1 .s2 = [] := rfl
    rw [h2_empty, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse,
      List.length_map] at hp2
    have hstk_end : Function.update (Function.update S1 .s1 []) .s2 (xs.map g) =
        (haltList (mapListFinTM2 g) out0).stk := by
      funext k
      cases k <;> simp [S1, mapListFinTM2, haltList, Function.update, hout0]
    rw [hstk_end] at hp2
    let ev1 : EvalsTo (mapListFinTM2 g).step (initList (mapListFinTM2 g) in0)
        (some ⟨some .s1, none, S1⟩) := ⟨xs.length + 1, hp1⟩
    let ev2 : EvalsTo (mapListFinTM2 g).step ⟨some .s1, none, S1⟩
        (some ⟨some .s2, none, (haltList (mapListFinTM2 g) out0).stk⟩) := ⟨xs.length + 1, hp2⟩
    let ev3 : EvalsTo (mapListFinTM2 g).step
        ⟨some .s2, none, (haltList (mapListFinTM2 g) out0).stk⟩
        (some (haltList (mapListFinTM2 g) out0)) := ⟨1, rfl⟩
    refine ⟨evalsTo_seq (evalsTo_seq ev1 ev2) ev3, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      id_eq]
    dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]
    omega

/-- Finite balanced-tree working alphabet (`14` symbols) supporting arbitrary nested pairs of unary
numbers, booleans, bitstrings, and flat `CircuitSym` lists without escaping `Fintype`. -/
inductive TreeSym : Type
  | lbr
  | rbr
  | sym (s : CircuitSym)
  deriving DecidableEq, Repr

instance : Inhabited TreeSym := ⟨.sym .sep⟩

instance : Fintype TreeSym :=
  Fintype.ofEquiv (Bool ⊕ CircuitSym)
    { toFun := fun
        | Sum.inl false => .lbr
        | Sum.inl true => .rbr
        | Sum.inr s => .sym s
      invFun := fun
        | .lbr => Sum.inl false
        | .rbr => Sum.inl true
        | .sym s => Sum.inr s
      left_inv := fun
        | Sum.inl false => rfl
        | Sum.inl true => rfl
        | Sum.inr _ => rfl
      right_inv := fun
        | .lbr => rfl
        | .rbr => rfl
        | .sym _ => rfl }

/-- Well-parenthesized `TreeSym` words (`lbr` and `rbr` balanced). -/
inductive Balanced : List TreeSym → Prop
  | nil : Balanced []
  | sym (s : CircuitSym) {xs : List TreeSym} : Balanced xs → Balanced (.sym s :: xs)
  | pair {u v : List TreeSym} : Balanced u → Balanced v → Balanced ((.lbr :: u ++ [.rbr]) ++ v)

lemma balanced_map_sym (l : List CircuitSym) : Balanced (l.map TreeSym.sym) := by
  induction l with
  | nil => exact Balanced.nil
  | cons s rest ih => exact Balanced.sym s ih

lemma balanced_replicate_sym (n : ℕ) (s : CircuitSym) :
    Balanced (List.replicate n (TreeSym.sym s)) := by
  have h : List.replicate n (TreeSym.sym s) = (List.replicate n s).map TreeSym.sym := by
    simp [List.map_replicate]
  rw [h]
  exact balanced_map_sym _

/-- Bundled balanced encoding of a type `α` into `List TreeSym`. -/
structure TreeEnc (α : Type) where
  encode : α → List TreeSym
  balanced : ∀ a : α, Balanced (encode a)

def boolEnc : TreeEnc Bool where
  encode b := if b then [.sym .tick] else []
  balanced b := by cases b <;> [exact Balanced.nil; exact Balanced.sym .tick Balanced.nil]

def natEnc : TreeEnc ℕ where
  encode n := List.replicate n (.sym .tick)
  balanced n := balanced_replicate_sym n .tick

def rawEnc : TreeEnc (List CircuitSym) where
  encode l := l.map .sym
  balanced := balanced_map_sym

def boolListEnc : TreeEnc (List Bool) where
  encode bs := bs.map fun b => if b then .sym .tick else .sym .sep
  balanced bs := by
    induction bs with
    | nil => exact Balanced.nil
    | cons b rest ih =>
        cases b <;> [exact Balanced.sym .sep ih; exact Balanced.sym .tick ih]

def pairEnc {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) : TreeEnc (α × β) where
  encode p := (.lbr :: ea.encode p.1 ++ [.rbr]) ++ eb.encode p.2
  balanced p := Balanced.pair (ea.balanced p.1) (eb.balanced p.2)

/-- Strengthened polynomial-time `TM2` computability certificate packaging Mathlib's
`Turing.TM2ComputableInPolyTime` together with `Fintype` witnesses for **every** internal stack
`k : tm.K` (not merely `tm.k₀`). -/
structure FinStackTM2ComputableInPolyTime {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) : Type 1 where
  toTM2 : TM2ComputableInPolyTime ea eb f
  stkAlphabetFin : ∀ k : toTM2.tm.K, Fintype (toTM2.tm.Γ k)

abbrev sumΓFintype {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (h₁ : ∀ k, Fintype (Γ₁ k)) (h₂ : ∀ k, Fintype (Γ₂ k)) :
    ∀ k : K₁ ⊕ K₂, Fintype (sumΓ Γ₁ Γ₂ k)
  | Sum.inl k => h₁ k
  | Sum.inr k => h₂ k

noncomputable def compFinStackTM2
    {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : FinStackTM2ComputableInPolyTime ea eb f)
    (hg : FinStackTM2ComputableInPolyTime eb ec g) :
    FinStackTM2ComputableInPolyTime ea ec (g ∘ f) where
  toTM2 := compComputableInPolyTime hf.toTM2 hg.toTM2
  stkAlphabetFin :=
    sumΓFintype (sumΓFintype hf.stkAlphabetFin (fun _ => inferInstance)) hg.stkAlphabetFin

noncomputable def mapListFinStackTM2
    {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    (g : αΓ → βΓ) :
    FinStackTM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (List.map g) where
  toTM2 := mapListComputableInPolyTime g
  stkAlphabetFin
    | .s0 => ‹Fintype αΓ›
    | .s1 => ‹Fintype βΓ›
    | .s2 => ‹Fintype βΓ›

/-- Polynomial-time finite-stack `TM2` computability between two `TreeEnc`-encoded types. -/
abbrev PolyComp {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) (f : α → β) : Type 1 :=
  FinStackTM2ComputableInPolyTime ea.encode eb.encode f

/-- Transport a `TM2ComputableInPolyTime` certificate along matching serialized inputs/outputs. -/
noncomputable def tm2Reencode
    {α₁ α₂ β₁ β₂ αΓ βΓ : Type}
    {ea₁ : α₁ → List αΓ} {ea₂ : α₂ → List αΓ}
    {eb₁ : β₁ → List βΓ} {eb₂ : β₂ → List βΓ}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    (hf : TM2ComputableInPolyTime ea₁ eb₁ f₁)
    (castIn : α₂ → α₁)
    (h_in : ∀ a₂, ea₁ (castIn a₂) = ea₂ a₂)
    (h_out : ∀ a₂, eb₁ (f₁ (castIn a₂)) = eb₂ (f₂ a₂)) :
    TM2ComputableInPolyTime ea₂ eb₂ f₂ where
  tm := hf.tm
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hf.outputAlphabet
  time := hf.time
  outputsFun a₂ := by
    simpa only [h_in a₂, h_out a₂] using hf.outputsFun (castIn a₂)

noncomputable def finStackReencode
    {α₁ α₂ β₁ β₂ αΓ βΓ : Type}
    {ea₁ : α₁ → List αΓ} {ea₂ : α₂ → List αΓ}
    {eb₁ : β₁ → List βΓ} {eb₂ : β₂ → List βΓ}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    (hf : FinStackTM2ComputableInPolyTime ea₁ eb₁ f₁)
    (castIn : α₂ → α₁)
    (h_in : ∀ a₂, ea₁ (castIn a₂) = ea₂ a₂)
    (h_out : ∀ a₂, eb₁ (f₁ (castIn a₂)) = eb₂ (f₂ a₂)) :
    FinStackTM2ComputableInPolyTime ea₂ eb₂ f₂ where
  toTM2 := tm2Reencode hf.toTM2 castIn h_in h_out
  stkAlphabetFin := hf.stkAlphabetFin

noncomputable def PolyComp.congr {α β : Type} {ea : TreeEnc α} {eb : TreeEnc β}
    {f g : α → β} (hfg : ∀ a, f a = g a) (hf : PolyComp ea eb f) : PolyComp ea eb g :=
  finStackReencode hf id (fun _ => rfl) (fun a => congrArg eb.encode (hfg a))

noncomputable def boolListToTree :
    FinStackTM2ComputableInPolyTime (id : List Bool → List Bool) boolListEnc.encode id :=
  finStackReencode
    (mapListFinStackTM2 fun b : Bool =>
      if b then TreeSym.sym .tick else TreeSym.sym .sep)
    id (fun _ => rfl) (fun _ => rfl)

noncomputable def treeToBoolList :
    FinStackTM2ComputableInPolyTime boolListEnc.encode (id : List Bool → List Bool) id :=
  finStackReencode
    (mapListFinStackTM2 fun t : TreeSym => decide (t = .sym .tick))
    boolListEnc.encode (fun _ => rfl)
    (fun bs => by
      dsimp [boolListEnc]
      rw [List.map_map]
      have h : ((fun t : TreeSym => decide (t = .sym .tick)) ∘
          fun b : Bool => if b then TreeSym.sym .tick else TreeSym.sym .sep) = id := by
        funext b; cases b <;> rfl
      rw [h, List.map_id])

noncomputable def circuitSymToRaw :
    FinStackTM2ComputableInPolyTime (id : List CircuitSym → List CircuitSym) rawEnc.encode id :=
  finStackReencode (mapListFinStackTM2 TreeSym.sym) id (fun _ => rfl) (fun _ => rfl)

noncomputable def rawToCircuitSym :
    FinStackTM2ComputableInPolyTime rawEnc.encode (id : List CircuitSym → List CircuitSym) id :=
  let unSym : TreeSym → CircuitSym
    | .sym s => s
    | _ => .sep
  finStackReencode (mapListFinStackTM2 unSym) rawEnc.encode (fun _ => rfl)
    (fun cs => by
      dsimp [rawEnc]
      rw [List.map_map]
      have h : (unSym ∘ TreeSym.sym) = id := by funext s; rfl
      rw [h, List.map_id])

noncomputable def rawLenPrim : PolyComp rawEnc natEnc List.length :=
  finStackReencode (mapListFinStackTM2 fun _ : TreeSym => TreeSym.sym .tick)
    rawEnc.encode (fun _ => rfl)
    (fun cs => by
      dsimp [rawEnc, natEnc]
      rw [List.map_map, Function.comp_def, List.map_const'])

noncomputable def boolListLenPrim : PolyComp boolListEnc natEnc List.length :=
  finStackReencode (mapListFinStackTM2 fun _ : TreeSym => TreeSym.sym .tick)
    boolListEnc.encode (fun _ => rfl)
    (fun bs => by
      dsimp [boolListEnc, natEnc]
      rw [List.map_map, Function.comp_def, List.map_const'])

/-! ## 5. Pair-Splitting, Structural `PolyComp` Combinators, and Bounded Iteration -/

lemma iterate_step_trans {α : Type*} (f : α → Option α) {m n : ℕ} {a b c : α}
    (h₁ : (flip bind f)^[m] (some a) = some b)
    (h₂ : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm m n, Function.iterate_add_apply, h₁, h₂]

lemma iterate_embedStmtL {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ σ₁ σ₂ : Type}
    (localM : Λ₁ → Turing.TM2.Stmt Γ₁ Λ₁ σ₁)
    (M : Λ → Turing.TM2.Stmt (sumΓ Γ₁ Γ₂) Λ (σ₁ × σ₂))
    (injΛ : Λ₁ → Λ) (doneΛ : Λ)
    (hM : ∀ l : Λ₁, M (injΛ l) = embedStmtL injΛ doneΛ (localM l)) :
    ∀ (n : ℕ) (l l' : Λ₁) (v₁ v₁' : σ₁) (S₁ S₁' : ∀ k, List (Γ₁ k))
      (v₂ : σ₂) (S₂ : ∀ k, List (Γ₂ k)),
      (flip bind (Turing.TM2.step localM))^[n] (some ⟨some l, v₁, S₁⟩) =
        some ⟨some l', v₁', S₁'⟩ →
      (flip bind (Turing.TM2.step M))^[n] (some ⟨some (injΛ l), (v₁, v₂), sumStk S₁ S₂⟩) =
        some ⟨some (injΛ l'), (v₁', v₂), sumStk S₁' S₂⟩
  | 0, l, l', v₁, v₁', S₁, S₁', v₂, S₂, h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq, Turing.TM2.Cfg.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
  | n + 1, l, l', v₁, v₁', S₁, S₁', v₂, S₂, h => by
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      have hstep : Turing.TM2.step localM ⟨some l, v₁, S₁⟩ =
          some (Turing.TM2.stepAux (localM l) v₁ S₁) := rfl
      rw [hstep] at h
      rcases hnext : Turing.TM2.stepAux (localM l) v₁ S₁ with ⟨ol₁, vn₁, Sn₁⟩
      rw [hnext] at h
      cases ol₁ with
      | none =>
          cases n with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq,
                Turing.TM2.Cfg.mk.injEq, reduceCtorEq] at h
              exact False.elim h.1
          | succ k =>
              rw [Function.iterate_succ_apply, flip_bind_some] at h
              have hnone : Turing.TM2.step localM ⟨none, vn₁, Sn₁⟩ = none := rfl
              rw [hnone, iterate_flip_bind_none] at h
              cases h
      | some l₁ =>
          rw [Function.iterate_succ_apply, flip_bind_some]
          dsimp only [Turing.TM2.step]
          rw [hM l, stepAux_embedStmtL injΛ doneΛ (localM l) v₁ v₂ S₁ S₂, hnext]
          exact iterate_embedStmtL localM M injΛ doneΛ hM n l₁ l' vn₁ v₁' Sn₁ S₁' v₂ S₂ h

inductive Stk5 : Type
  | s0 | s1 | s2 | s3 | s4
  deriving DecidableEq

instance : Fintype Stk5 where
  elems := {.s0, .s1, .s2, .s3, .s4}
  complete x := by cases x <;> simp

inductive Lbl8 : Type
  | l0 | l1 | l2 | l3 | l4 | l5 | l6 | l7
  deriving DecidableEq

instance : Fintype Lbl8 where
  elems := {.l0, .l1, .l2, .l3, .l4, .l5, .l6, .l7}
  complete x := by cases x <;> simp

abbrev treeStk5Γ : Stk5 → Type := fun _ => TreeSym

/-- Linear-time loop emptying stack `k_src` using an `Option TreeSym` scratch slot. -/
def clearStkStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_src : K)
    (getOpt : σ → Option TreeSym) (setOpt : σ → Option TreeSym → σ)
    (lbl nextLbl : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  .pop k_src (fun v x => setOpt v (x.map fun _ => TreeSym.lbr))
    (.branch (fun v => (getOpt v).isSome)
      (.load (fun v => setOpt v none) (.goto fun _ => lbl))
      (.load (fun v => setOpt v none) (.goto fun _ => nextLbl)))

lemma clearStk_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (k_src : K)
    (getOpt : σ → Option TreeSym) (setOpt : σ → Option TreeSym → σ)
    (hget_set : ∀ v o, getOpt (setOpt v o) = o)
    (hset_set : ∀ v o₁ o₂, setOpt (setOpt v o₁) o₂ = setOpt v o₂)
    (hset_get : ∀ v, setOpt v (getOpt v) = v)
    (lbl nextLbl : Λ)
    (hM : M lbl = clearStkStmt k_src getOpt setOpt lbl nextLbl) :
    ∀ (xs : List (Γ k_src)) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_src = xs →
      (flip bind (Turing.TM2.step M))^[xs.length + 1] (some ⟨some lbl, v, S⟩) =
        some ⟨some nextLbl, v, Function.update S k_src []⟩
  | [], v, S, hv0, hS => by
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
        Turing.TM2.step, hM, clearStkStmt, Turing.TM2.stepAux, hS, List.head?_nil,
        Option.map_none, List.tail_nil, hget_set, Option.isSome_none, cond, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      rw [hv_eq]
  | _ :: rest, v, S, hv0, hS => by
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      simp only [Turing.TM2.step, hM, clearStkStmt, Turing.TM2.stepAux, hS, List.head?_cons,
        Option.map_some, List.tail_cons, hget_set, Option.isSome_some, cond, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      rw [hv_eq]
      let S' := Function.update S k_src rest
      change (flip bind (Turing.TM2.step M))^[rest.length + 1] (some ⟨some lbl, v, S'⟩) = _
      rw [clearStk_evals M k_src getOpt setOpt hget_set hset_set hset_get lbl nextLbl hM
        rest v S' hv0 (Function.update_self ..)]
      simp [S', Function.update_idem]

/-- Single-step statement pushing a fixed list `cs` onto `k_dst` (in reverse order of `cs`). -/
def pushConstStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_dst : K) : List (Γ k_dst) → Λ → Turing.TM2.Stmt Γ Λ σ
  | [], nextLbl => .goto fun _ => nextLbl
  | c :: cs, nextLbl => .push k_dst (fun _ => c) (pushConstStmt k_dst cs nextLbl)

lemma stepAux_pushConstStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k_dst : K) (cs : List (Γ k_dst)) (nextLbl : Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (pushConstStmt k_dst cs nextLbl) v S =
      ⟨some nextLbl, v, Function.update S k_dst (cs.reverse ++ S k_dst)⟩ := by
  induction cs generalizing S with
  | nil =>
      simp only [pushConstStmt, Turing.TM2.stepAux, List.reverse_nil, List.nil_append]
      congr 1; funext k
      by_cases hk : k = k_dst
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]
  | cons c rest ih =>
      simp only [pushConstStmt, Turing.TM2.stepAux]
      rw [ih (Function.update S k_dst (c :: S k_dst))]
      congr 1; funext k
      by_cases hk : k = k_dst
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]

/-- Generic 1-pass stack-pop-and-dual-push loop transferring `k_src` in reverse onto both
`k_dst₁` and `k_dst₂`. -/
def dupRevTransferStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_src k_dst₁ k_dst₂ : K)
    (map₁ : Γ k_src → Γ k_dst₁) (dflt₁ : Γ k_dst₁)
    (map₂ : Γ k_src → Γ k_dst₂) (dflt₂ : Γ k_dst₂)
    (getOpt : σ → Option (Γ k_src)) (setOpt : σ → Option (Γ k_src) → σ)
    (lbl nextLbl : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  .pop k_src (fun v x => setOpt v x)
    (.branch (fun v => (getOpt v).isSome)
      (.push k_dst₁ (fun v => Option.elim (getOpt v) dflt₁ map₁)
        (.push k_dst₂ (fun v => Option.elim (getOpt v) dflt₂ map₂)
          (.load (fun v => setOpt v none) (.goto fun _ => lbl))))
      (.load (fun v => setOpt v none) (.goto fun _ => nextLbl)))

lemma dupRevTransfer_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ)
    (k_src k_dst₁ k_dst₂ : K)
    (hne₀₁ : k_src ≠ k_dst₁) (hne₀₂ : k_src ≠ k_dst₂) (hne₁₂ : k_dst₁ ≠ k_dst₂)
    (map₁ : Γ k_src → Γ k_dst₁) (dflt₁ : Γ k_dst₁)
    (map₂ : Γ k_src → Γ k_dst₂) (dflt₂ : Γ k_dst₂)
    (getOpt : σ → Option (Γ k_src)) (setOpt : σ → Option (Γ k_src) → σ)
    (hget_set : ∀ v o, getOpt (setOpt v o) = o)
    (hset_set : ∀ v o₁ o₂, setOpt (setOpt v o₁) o₂ = setOpt v o₂)
    (hset_get : ∀ v, setOpt v (getOpt v) = v)
    (lbl nextLbl : Λ)
    (hM : M lbl = dupRevTransferStmt k_src k_dst₁ k_dst₂ map₁ dflt₁ map₂ dflt₂
      getOpt setOpt lbl nextLbl) :
    ∀ (xs : List (Γ k_src)) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_src = xs →
      (flip bind (Turing.TM2.step M))^[xs.length + 1] (some ⟨some lbl, v, S⟩) =
        some ⟨some nextLbl, v,
          Function.update
            (Function.update (Function.update S k_src []) k_dst₁
              ((xs.map map₁).reverse ++ S k_dst₁))
            k_dst₂ ((xs.map map₂).reverse ++ S k_dst₂)⟩
  | [], v, S, hv0, hS => by
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
        Turing.TM2.step, hM, dupRevTransferStmt, Turing.TM2.stepAux, hS, List.head?_nil,
        List.tail_nil, hget_set, Option.isSome_none, cond, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      rw [hv_eq]
      congr 2; funext k
      by_cases hk2 : k = k_dst₂
      · subst hk2; simp [Function.update, hne₀₂.symm]
      · by_cases hk1 : k = k_dst₁
        · subst hk1; simp [Function.update, hk2, hne₀₁.symm]
        · by_cases hk0 : k = k_src
          · subst hk0; simp [Function.update, hk2, hk1]
          · simp [Function.update, hk2, hk1, hk0]
  | x :: rest, v, S, hv0, hS => by
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      simp only [Turing.TM2.step, hM, dupRevTransferStmt, Turing.TM2.stepAux, hS, List.head?_cons,
        List.tail_cons, hget_set, Option.isSome_some, cond, Option.elim_some, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      have hd1 : Function.update S k_src rest k_dst₁ = S k_dst₁ :=
        Function.update_of_ne hne₀₁.symm ..
      have hd2 : Function.update (Function.update S k_src rest) k_dst₁
          (map₁ x :: S k_dst₁) k_dst₂ = S k_dst₂ := by
        rw [Function.update_of_ne hne₁₂.symm, Function.update_of_ne hne₀₂.symm]
      rw [hv_eq, hd1, hd2]
      let S' := Function.update
        (Function.update (Function.update S k_src rest) k_dst₁ (map₁ x :: S k_dst₁))
        k_dst₂ (map₂ x :: S k_dst₂)
      have hS'_src : S' k_src = rest := by
        dsimp [S']
        rw [Function.update_of_ne hne₀₂, Function.update_of_ne hne₀₁, Function.update_self]
      change (flip bind (Turing.TM2.step M))^[rest.length + 1] (some ⟨some lbl, v, S'⟩) = _
      rw [dupRevTransfer_evals M k_src k_dst₁ k_dst₂ hne₀₁ hne₀₂ hne₁₂
        map₁ dflt₁ map₂ dflt₂ getOpt setOpt hget_set hset_set hset_get lbl nextLbl hM
        rest v S' hv0 hS'_src]
      congr 2; funext k
      by_cases hk2 : k = k_dst₂
      · subst hk2; simp [S', Function.update]
      · by_cases hk1 : k = k_dst₁
        · subst hk1; simp [S', Function.update, hk2]
        · by_cases hk0 : k = k_src
          · subst hk0; simp [Function.update, hk2, hk1]
          · simp [S', Function.update, hk2, hk1, hk0]

/-- Balanced-parenthesis scanner popping `u` from `k_src` onto `k_dst` (in reverse) until the
matching closing `.rbr` at depth `0` (`k_dep` empty), leaving the suffix after `.rbr` on `k_src`. -/
def scanBalancedStmt {K : Type} {Λ : Type}
    (k_src k_dst k_dep : K) (lbl nextLbl : Λ) :
    Turing.TM2.Stmt (fun _ : K => TreeSym) Λ (Option TreeSym) :=
  .pop k_src (fun _ x => x)
    (.branch (fun v => decide (v = some .lbr))
      (.push k_dst (fun _ => .lbr)
        (.push k_dep (fun _ => .lbr)
          (.load (fun _ => none) (.goto fun _ => lbl))))
      (.branch (fun v => decide (v = some .rbr))
        (.pop k_dep (fun _ d => d)
          (.branch (fun v => v.isSome)
            (.push k_dst (fun _ => .rbr)
              (.load (fun _ => none) (.goto fun _ => lbl)))
            (.load (fun _ => none) (.goto fun _ => nextLbl))))
        (.branch (fun v => v.isSome)
          (.push k_dst (fun v => v.getD (.sym .sep))
            (.load (fun _ => none) (.goto fun _ => lbl)))
          (.load (fun _ => none) (.goto fun _ => nextLbl)))))

lemma scanBalanced_inner {K : Type} [DecidableEq K] {Λ : Type}
    (M : Λ → Turing.TM2.Stmt (fun _ : K => TreeSym) Λ (Option TreeSym))
    (k_src k_dst k_dep : K)
    (hne_sd : k_src ≠ k_dst) (hne_sp : k_src ≠ k_dep) (hne_dp : k_dst ≠ k_dep)
    (lbl nextLbl : Λ)
    (hM : M lbl = scanBalancedStmt k_src k_dst k_dep lbl nextLbl) :
    ∀ {u : List TreeSym} (_ : Balanced u) (rest : List TreeSym) (d : ℕ)
      (S : K → List TreeSym),
      S k_src = u ++ rest →
      S k_dep = List.replicate d .lbr →
      (flip bind (Turing.TM2.step M))^[u.length] (some ⟨some lbl, none, S⟩) =
        some ⟨some lbl, none,
          Function.update (Function.update S k_src rest) k_dst (u.reverse ++ S k_dst)⟩ := by
  intro u hu
  induction hu with
  | nil =>
      intro rest d S hsrc _
      simp only [List.length_nil, Function.iterate_zero_apply, Option.some.injEq,
        Turing.TM2.Cfg.mk.injEq, true_and]
      simp only [List.nil_append, List.reverse_nil] at hsrc ⊢
      funext k
      by_cases hkd : k = k_dst
      · subst hkd; simp [Function.update]
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd, hsrc]
        · simp [Function.update, hkd, hks]
  | @sym s xs _ ih =>
      intro rest d S hsrc hdep
      rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some]
      simp only [List.cons_append] at hsrc
      simp only [Turing.TM2.step, hM, scanBalancedStmt, Turing.TM2.stepAux, hsrc, List.head?_cons,
        List.tail_cons, Option.some.injEq, reduceCtorEq, decide_false, cond, Option.isSome_some,
        Option.getD_some]
      have hdst0 : Function.update S k_src (xs ++ rest) k_dst = S k_dst :=
        Function.update_of_ne hne_sd.symm ..
      rw [hdst0]
      let S₁ := Function.update (Function.update S k_src (xs ++ rest)) k_dst (.sym s :: S k_dst)
      have hS₁_src : S₁ k_src = xs ++ rest := by
        dsimp [S₁]; rw [Function.update_of_ne hne_sd, Function.update_self]
      have hS₁_dep : S₁ k_dep = List.replicate d .lbr := by
        dsimp [S₁]; rw [Function.update_of_ne hne_dp.symm, Function.update_of_ne hne_sp.symm, hdep]
      rw [ih rest d S₁ hS₁_src hS₁_dep]
      congr 2; funext k
      by_cases hkd : k = k_dst
      · subst hkd; simp [S₁, Function.update, List.reverse_cons, List.append_assoc]
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd]
        · simp [S₁, Function.update, hkd, hks]
  | @pair u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
      intro rest d S hsrc hdep
      have hsrc' : S k_src = .lbr :: (u₁ ++ (.rbr :: (u₂ ++ rest))) := by
        simpa [List.append_assoc] using hsrc
      -- Step 1: pop `.lbr`, push `.lbr` onto `k_dst` and `k_dep`.
      have hstep1 : (flip bind (Turing.TM2.step M))^[1] (some ⟨some lbl, none, S⟩) =
          some ⟨some lbl, none,
            Function.update
              (Function.update
                (Function.update S k_src (u₁ ++ (.rbr :: (u₂ ++ rest))))
                k_dst (.lbr :: S k_dst))
              k_dep (List.replicate (d + 1) .lbr)⟩ := by
        simp only [Function.iterate_one, flip_bind_some, Turing.TM2.step, hM, scanBalancedStmt,
          Turing.TM2.stepAux, hsrc', List.head?_cons, List.tail_cons, decide_true, cond]
        have hd0 : Function.update S k_src (u₁ ++ (.rbr :: (u₂ ++ rest))) k_dst = S k_dst :=
          Function.update_of_ne hne_sd.symm ..
        have hp0 : Function.update
            (Function.update S k_src (u₁ ++ (.rbr :: (u₂ ++ rest)))) k_dst (.lbr :: S k_dst)
            k_dep = List.replicate d .lbr := by
          rw [Function.update_of_ne hne_dp.symm, Function.update_of_ne hne_sp.symm, hdep]
        rw [hd0, hp0, List.replicate_succ]
      let S₁ := Function.update
        (Function.update
          (Function.update S k_src (u₁ ++ (.rbr :: (u₂ ++ rest))))
          k_dst (.lbr :: S k_dst))
        k_dep (List.replicate (d + 1) .lbr)
      -- Step 2: `u₁.length` steps on `u₁` at depth `d + 1`.
      have hS₁_src : S₁ k_src = u₁ ++ (.rbr :: (u₂ ++ rest)) := by
        dsimp [S₁]
        rw [Function.update_of_ne hne_sp, Function.update_of_ne hne_sd, Function.update_self]
      have hS₁_dep : S₁ k_dep = List.replicate (d + 1) .lbr := Function.update_self ..
      have hstep2 := ih₁ (.rbr :: (u₂ ++ rest)) (d + 1) S₁ hS₁_src hS₁_dep
      let S₂ := Function.update (Function.update S₁ k_src (.rbr :: (u₂ ++ rest))) k_dst
        (u₁.reverse ++ S₁ k_dst)
      -- Step 3: pop `.rbr` and pop `k_dep` (`d + 1 -> d`), push `.rbr` onto `k_dst`.
      have hS₂_src : S₂ k_src = .rbr :: (u₂ ++ rest) := by
        dsimp [S₂]; rw [Function.update_of_ne hne_sd, Function.update_self]
      have hS₂_dep : S₂ k_dep = .lbr :: List.replicate d .lbr := by
        dsimp [S₂]
        rw [Function.update_of_ne hne_dp.symm, Function.update_of_ne hne_sp.symm, hS₁_dep,
          List.replicate_succ]
      have hstep3 : (flip bind (Turing.TM2.step M))^[1] (some ⟨some lbl, none, S₂⟩) =
          some ⟨some lbl, none,
            Function.update
              (Function.update
                (Function.update S₂ k_src (u₂ ++ rest))
                k_dep (List.replicate d .lbr))
              k_dst (.rbr :: S₂ k_dst)⟩ := by
        simp only [Function.iterate_one, flip_bind_some, Turing.TM2.step, hM, scanBalancedStmt,
          Turing.TM2.stepAux, hS₂_src, List.head?_cons, List.tail_cons, Option.some.injEq,
          reduceCtorEq, decide_false, decide_true, cond]
        have hp2 : Function.update S₂ k_src (u₂ ++ rest) k_dep =
            .lbr :: List.replicate d .lbr := by
          rw [Function.update_of_ne hne_sp.symm, hS₂_dep]
        rw [hp2]
        simp only [List.head?_cons, List.tail_cons, Option.isSome_some]
        have hd2 : Function.update
            (Function.update S₂ k_src (u₂ ++ rest)) k_dep (List.replicate d .lbr) k_dst =
            S₂ k_dst := by
          rw [Function.update_of_ne hne_dp, Function.update_of_ne hne_sd.symm]
        rw [hd2]
      let S₃ := Function.update
        (Function.update
          (Function.update S₂ k_src (u₂ ++ rest))
          k_dep (List.replicate d .lbr))
        k_dst (.rbr :: S₂ k_dst)
      -- Step 4: `u₂.length` steps on `u₂` at depth `d`.
      have hS₃_src : S₃ k_src = u₂ ++ rest := by
        dsimp [S₃]
        rw [Function.update_of_ne hne_sd, Function.update_of_ne hne_sp, Function.update_self]
      have hS₃_dep : S₃ k_dep = List.replicate d .lbr := by
        dsimp [S₃]; rw [Function.update_of_ne hne_dp.symm, Function.update_self]
      have hstep4 := ih₂ rest d S₃ hS₃_src hS₃_dep
      have htot := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ hstep1 hstep2) hstep3) hstep4
      have hlen : 1 + u₁.length + 1 + u₂.length = ((TreeSym.lbr :: u₁ ++ [TreeSym.rbr]) ++ u₂).length := by
        simp; omega
      rw [hlen] at htot
      refine htot.trans ?_
      congr 2; funext k
      by_cases hkd : k = k_dst
      · subst hkd
        have hS₁_dst : S₁ k = .lbr :: S k := by
          dsimp [S₁]; rw [Function.update_of_ne hne_dp, Function.update_self]
        have hS₂_dst : S₂ k = u₁.reverse ++ (.lbr :: S k) := by
          dsimp [S₂]; rw [Function.update_self, hS₁_dst]
        have hS₃_dst : S₃ k = .rbr :: (u₁.reverse ++ (.lbr :: S k)) := by
          dsimp [S₃]; rw [Function.update_self, hS₂_dst]
        simp [Function.update, hS₃_dst, List.append_assoc]
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd]
        · by_cases hkp : k = k_dep
          · subst hkp
            simp [S₃, Function.update, hkd, hks, hdep]
          · simp [S₃, S₂, S₁, Function.update, hkd, hks, hkp]

/-- Full `pairEnc` splitting lemma: starting at `lblOpen` (which pops the leading `.lbr` and jumps
to `lblScan`), in `u.length + 2` steps `(.lbr :: u ++ [.rbr]) ++ v` on `k_src` splits into
`k_dst := u.reverse ++ S k_dst` and `k_src := v`, with `k_dep` remaining `[]`. -/
lemma splitPair_evals {K : Type} [DecidableEq K] {Λ : Type}
    (M : Λ → Turing.TM2.Stmt (fun _ : K => TreeSym) Λ (Option TreeSym))
    (k_src k_dst k_dep : K)
    (hne_sd : k_src ≠ k_dst) (hne_sp : k_src ≠ k_dep) (hne_dp : k_dst ≠ k_dep)
    (lblOpen lblScan nextLbl : Λ)
    (hOpen : M lblOpen = .pop k_src (fun _ _ => none) (.goto fun _ => lblScan))
    (hScan : M lblScan = scanBalancedStmt k_src k_dst k_dep lblScan nextLbl)
    {u : List TreeSym} (hu : Balanced u) (v : List TreeSym)
    (S : K → List TreeSym)
    (hsrc : S k_src = (.lbr :: u ++ [.rbr]) ++ v)
    (hdep : S k_dep = []) :
    (flip bind (Turing.TM2.step M))^[u.length + 2] (some ⟨some lblOpen, none, S⟩) =
      some ⟨some nextLbl, none,
        Function.update (Function.update S k_src v) k_dst (u.reverse ++ S k_dst)⟩ := by
  have hsrc' : S k_src = .lbr :: (u ++ (.rbr :: v)) := by
    simpa [List.append_assoc] using hsrc
  have h1 : (flip bind (Turing.TM2.step M))^[1] (some ⟨some lblOpen, none, S⟩) =
      some ⟨some lblScan, none, Function.update S k_src (u ++ (.rbr :: v))⟩ := by
    change Turing.TM2.step M ⟨some lblOpen, none, S⟩ = _
    simp [Turing.TM2.step, hOpen, Turing.TM2.stepAux, hsrc']
  let S₁ := Function.update S k_src (u ++ (.rbr :: v))
  have hS₁_dep : S₁ k_dep = List.replicate 0 .lbr := by
    dsimp [S₁]; rw [Function.update_of_ne hne_sp.symm, hdep]
  have h2 := scanBalanced_inner M k_src k_dst k_dep hne_sd hne_sp hne_dp lblScan nextLbl hScan
    hu (.rbr :: v) 0 S₁ (Function.update_self ..) hS₁_dep
  let S₂ := Function.update (Function.update S₁ k_src (.rbr :: v)) k_dst (u.reverse ++ S₁ k_dst)
  have hS₂_src : S₂ k_src = .rbr :: v := by
    dsimp [S₂]; rw [Function.update_of_ne hne_sd, Function.update_self]
  have hS₂_dep : S₂ k_dep = [] := by
    dsimp [S₂, S₁]
    rw [Function.update_of_ne hne_dp.symm, Function.update_of_ne hne_sp.symm,
      Function.update_of_ne hne_sp.symm, hdep]
  have hp : Function.update S₂ k_src v k_dep = [] := by
    rw [Function.update_of_ne hne_sp.symm, hS₂_dep]
  have h3 : (flip bind (Turing.TM2.step M))^[1] (some ⟨some lblScan, none, S₂⟩) =
      some ⟨some nextLbl, none, Function.update S₂ k_src v⟩ := by
    change Turing.TM2.step M ⟨some lblScan, none, S₂⟩ = _
    simp only [Turing.TM2.step, hScan, scanBalancedStmt, Turing.TM2.stepAux, hS₂_src,
      List.head?_cons, List.tail_cons, Option.some.injEq, reduceCtorEq, decide_false, decide_true,
      cond, hp, List.head?_nil, List.tail_nil, Option.isSome_none]
    congr 1
    funext k
    by_cases hkp : k = k_dep
    · subst hkp; rw [Function.update_self]; exact hp.symm
    · rw [Function.update_of_ne hkp]
  have htot := iterate_step_trans _ (iterate_step_trans _ h1 h2) h3
  rw [show 1 + u.length + 1 = u.length + 2 by omega] at htot
  refine htot.trans ?_
  congr 2; funext k
  by_cases hkd : k = k_dst
  · subst hkd
    have hS₁_dst : S₁ k = S k := Function.update_of_ne hne_sd.symm ..
    simp [S₂, Function.update, hne_sd.symm, hS₁_dst]
  · by_cases hks : k = k_src
    · subst hks; simp [Function.update, hkd]
    · simp [S₂, S₁, Function.update, hkd, hks]

/-! ### Core `PolyComp` Structural Combinators (`idComp`, `seq`, `const`, `fst`, `snd`, `dup`, `swap`) -/

noncomputable def PolyComp.idComp {α : Type} (ea : TreeEnc α) : PolyComp ea ea _root_.id :=
  finStackReencode (mapListFinStackTM2 (_root_.id : TreeSym → TreeSym))
    ea.encode (fun _ => rfl) (fun a => List.map_id (ea.encode a))

noncomputable def PolyComp.seq {α β γ : Type} {ea : TreeEnc α} {eb : TreeEnc β}
    {ec : TreeEnc γ} {f : α → β} {g : β → γ}
    (hf : PolyComp ea eb f) (hg : PolyComp eb ec g) :
    PolyComp ea ec (fun a => g (f a)) :=
  compFinStackTM2 hf hg

def constTreeProg (cs : List TreeSym) :
    Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => clearStkStmt .s0 id (fun _ o => o) .l0 .l1
  | .l1 => pushConstStmt .s4 cs.reverse .l2
  | _ => .halt

abbrev constTreeFinTM2 (cs : List TreeSym) : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := constTreeProg cs

noncomputable def PolyComp.const {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) (b : β) :
    PolyComp ea eb (fun _ => b) where
  stkAlphabetFin := fun _ => inferInstance
  toTM2 :=
    { tm := constTreeFinTM2 (eb.encode b)
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.X + Polynomial.C 3
      outputsFun := fun a => by
        let cs := eb.encode b
        let tm := constTreeFinTM2 cs
        let in0 := List.map (Equiv.refl TreeSym).invFun (ea.encode a)
        let out0 := List.map (Equiv.refl TreeSym).invFun cs
        have hin0 : in0 = ea.encode a := List.map_id _
        have hout0 : out0 = cs := List.map_id _
        have h0_stk : (initList tm in0).stk .s0 = ea.encode a := by
          have h1 := initList_stk_eq tm in0; dsimp only [tm, constTreeFinTM2] at h1
          exact h1.trans hin0
        have hp1 := clearStk_evals (constTreeProg cs) .s0 id (fun _ o => o)
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l0 .l1 rfl
          (ea.encode a) none (initList tm in0).stk rfl h0_stk
        let S₁ := Function.update (initList tm in0).stk .s0 []
        have hp2 : (flip bind tm.step)^[1] (some ⟨some .l1, none, S₁⟩) =
            some ⟨some .l2, none, (haltList tm out0).stk⟩ := by
          change some (Turing.TM2.stepAux (pushConstStmt .s4 cs.reverse Lbl8.l2) none S₁) = _
          rw [stepAux_pushConstStmt, List.reverse_reverse]
          have hs4 : S₁ .s4 = [] := rfl
          rw [hs4, List.append_nil]
          congr 2; funext k
          cases k <;> simp [S₁, tm, constTreeFinTM2, initList, haltList, Function.update, hout0]
        let ev1 : EvalsTo tm.step (initList tm in0) (some ⟨some .l1, none, S₁⟩) :=
          ⟨(ea.encode a).length + 1, hp1⟩
        let ev2 : EvalsTo tm.step ⟨some .l1, none, S₁⟩
            (some ⟨some .l2, none, (haltList tm out0).stk⟩) := ⟨1, hp2⟩
        let ev3 : EvalsTo tm.step ⟨some .l2, none, (haltList tm out0).stk⟩
            (some (haltList tm out0)) := ⟨1, rfl⟩
        refine ⟨evalsTo_seq (evalsTo_seq ev1 ev2) ev3, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]
        omega }

def fstTreeProg : Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => .pop .s0 (fun _ _ => none) (.goto fun _ => .l1)
  | .l1 => scanBalancedStmt .s0 .s1 .s2 .l1 .l2
  | .l2 => clearStkStmt .s0 id (fun _ o => o) .l2 .l3
  | .l3 => revTransferStmt (Γ := treeStk5Γ) .s1 .s4 id (.sym .sep) id (fun _ o => o) .l3 .l4
  | _ => .halt

abbrev fstTreeFinTM2 : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := fstTreeProg

noncomputable def PolyComp.fst {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) :
    PolyComp (pairEnc ea eb) ea Prod.fst where
  stkAlphabetFin := fun _ => inferInstance
  toTM2 :=
    { tm := fstTreeFinTM2
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 5
      outputsFun := fun p => by
        let u := ea.encode p.1
        let v := eb.encode p.2
        let in0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc ea eb).encode p)
        let out0 := List.map (Equiv.refl TreeSym).invFun u
        have hin0 : in0 = (.lbr :: u ++ [.rbr]) ++ v := List.map_id _
        have hout0 : out0 = u := List.map_id _
        have h0_stk : (initList fstTreeFinTM2 in0).stk .s0 = (.lbr :: u ++ [.rbr]) ++ v := by
          have h1 := initList_stk_eq fstTreeFinTM2 in0
          dsimp only [fstTreeFinTM2] at h1; exact h1.trans hin0
        have hp1 := splitPair_evals fstTreeProg .s0 .s1 .s2 (by decide) (by decide) (by decide)
          .l0 .l1 .l2 rfl rfl (ea.balanced p.1) v (initList fstTreeFinTM2 in0).stk h0_stk rfl
        have hs1_empty : (initList fstTreeFinTM2 in0).stk .s1 = [] := rfl
        rw [hs1_empty, List.append_nil] at hp1
        let S₁ := Function.update
          (Function.update (initList fstTreeFinTM2 in0).stk .s0 v) .s1 u.reverse
        have hS₁_s0 : S₁ .s0 = v := by
          dsimp [S₁]; rw [Function.update_of_ne (by decide), Function.update_self]
        have hp2 := clearStk_evals fstTreeProg .s0 id (fun _ o => o)
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
          v none S₁ rfl hS₁_s0
        let S₂ := Function.update S₁ .s0 []
        have hS₂_s1 : S₂ .s1 = u.reverse := by
          dsimp [S₂, S₁]; rw [Function.update_of_ne (by decide), Function.update_self]
        have hp3 := revTransfer_evals fstTreeProg .s1 .s4 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l3 .l4 rfl
          u.reverse none S₂ rfl hS₂_s1
        have hs4_empty : S₂ .s4 = [] := rfl
        rw [hs4_empty, List.append_nil, List.map_id, List.reverse_reverse,
          List.length_reverse] at hp3
        have hstk_end : Function.update (Function.update S₂ .s1 []) .s4 u =
            (haltList fstTreeFinTM2 out0).stk := by
          funext k
          cases k <;> simp [S₂, S₁, fstTreeFinTM2, initList, haltList, Function.update, hout0]
        rw [hstk_end] at hp3
        let ev1 : EvalsTo fstTreeFinTM2.step (initList fstTreeFinTM2 in0)
            (some ⟨some .l2, none, S₁⟩) := ⟨u.length + 2, hp1⟩
        let ev2 : EvalsTo fstTreeFinTM2.step ⟨some .l2, none, S₁⟩
            (some ⟨some .l3, none, S₂⟩) := ⟨v.length + 1, hp2⟩
        let ev3 : EvalsTo fstTreeFinTM2.step ⟨some .l3, none, S₂⟩
            (some ⟨some .l4, none, (haltList fstTreeFinTM2 out0).stk⟩) := ⟨u.length + 1, hp3⟩
        let ev4 : EvalsTo fstTreeFinTM2.step
            ⟨some .l4, none, (haltList fstTreeFinTM2 out0).stk⟩
            (some (haltList fstTreeFinTM2 out0)) := ⟨1, rfl⟩
        have hlen : ((pairEnc ea eb).encode p).length = u.length + v.length + 2 := by
          dsimp [pairEnc, u, v]; simp; omega
        refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          hlen]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4]
        omega }

def sndTreeProg : Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => .pop .s0 (fun _ _ => none) (.goto fun _ => .l1)
  | .l1 => scanBalancedStmt .s0 .s1 .s2 .l1 .l2
  | .l2 => clearStkStmt .s1 id (fun _ o => o) .l2 .l3
  | .l3 => revTransferStmt (Γ := treeStk5Γ) .s0 .s1 id (.sym .sep) id (fun _ o => o) .l3 .l4
  | .l4 => revTransferStmt (Γ := treeStk5Γ) .s1 .s4 id (.sym .sep) id (fun _ o => o) .l4 .l5
  | _ => .halt

abbrev sndTreeFinTM2 : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := sndTreeProg

noncomputable def PolyComp.snd {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) :
    PolyComp (pairEnc ea eb) eb Prod.snd where
  stkAlphabetFin := fun _ => inferInstance
  toTM2 :=
    { tm := sndTreeFinTM2
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 6
      outputsFun := fun p => by
        let u := ea.encode p.1
        let v := eb.encode p.2
        let in0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc ea eb).encode p)
        let out0 := List.map (Equiv.refl TreeSym).invFun v
        have hin0 : in0 = (.lbr :: u ++ [.rbr]) ++ v := List.map_id _
        have hout0 : out0 = v := List.map_id _
        have h0_stk : (initList sndTreeFinTM2 in0).stk .s0 = (.lbr :: u ++ [.rbr]) ++ v := by
          have h1 := initList_stk_eq sndTreeFinTM2 in0
          dsimp only [sndTreeFinTM2] at h1; exact h1.trans hin0
        have hp1 := splitPair_evals sndTreeProg .s0 .s1 .s2 (by decide) (by decide) (by decide)
          .l0 .l1 .l2 rfl rfl (ea.balanced p.1) v (initList sndTreeFinTM2 in0).stk h0_stk rfl
        have hs1_empty : (initList sndTreeFinTM2 in0).stk .s1 = [] := rfl
        rw [hs1_empty, List.append_nil] at hp1
        let S₁ := Function.update
          (Function.update (initList sndTreeFinTM2 in0).stk .s0 v) .s1 u.reverse
        have hp2 := clearStk_evals sndTreeProg .s1 id (fun _ o => o)
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
          u.reverse none S₁ rfl (Function.update_self ..)
        rw [List.length_reverse] at hp2
        let S₂ := Function.update S₁ .s1 []
        have hS₂_s0 : S₂ .s0 = v := by
          dsimp [S₂, S₁]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self]
        have hp3 := revTransfer_evals sndTreeProg .s0 .s1 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l3 .l4 rfl
          v none S₂ rfl hS₂_s0
        have hS₂_s1 : S₂ .s1 = [] := Function.update_self ..
        rw [hS₂_s1, List.append_nil, List.map_id] at hp3
        let S₃ := Function.update (Function.update S₂ .s0 []) .s1 v.reverse
        have hp4 := revTransfer_evals sndTreeProg .s1 .s4 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l4 .l5 rfl
          v.reverse none S₃ rfl (Function.update_self ..)
        have hS₃_s4 : S₃ .s4 = [] := rfl
        rw [hS₃_s4, List.append_nil, List.map_id, List.reverse_reverse,
          List.length_reverse] at hp4
        have hstk_end : Function.update (Function.update S₃ .s1 []) .s4 v =
            (haltList sndTreeFinTM2 out0).stk := by
          funext k
          cases k <;> simp [S₃, S₂, S₁, sndTreeFinTM2, initList, haltList, Function.update, hout0]
        rw [hstk_end] at hp4
        let ev1 : EvalsTo sndTreeFinTM2.step (initList sndTreeFinTM2 in0)
            (some ⟨some .l2, none, S₁⟩) := ⟨u.length + 2, hp1⟩
        let ev2 : EvalsTo sndTreeFinTM2.step ⟨some .l2, none, S₁⟩
            (some ⟨some .l3, none, S₂⟩) := ⟨u.length + 1, hp2⟩
        let ev3 : EvalsTo sndTreeFinTM2.step ⟨some .l3, none, S₂⟩
            (some ⟨some .l4, none, S₃⟩) := ⟨v.length + 1, hp3⟩
        let ev4 : EvalsTo sndTreeFinTM2.step ⟨some .l4, none, S₃⟩
            (some ⟨some .l5, none, (haltList sndTreeFinTM2 out0).stk⟩) := ⟨v.length + 1, hp4⟩
        let ev5 : EvalsTo sndTreeFinTM2.step
            ⟨some .l5, none, (haltList sndTreeFinTM2 out0).stk⟩
            (some (haltList sndTreeFinTM2 out0)) := ⟨1, rfl⟩
        have hlen : ((pairEnc ea eb).encode p).length = u.length + v.length + 2 := by
          dsimp [pairEnc, u, v]; simp; omega
        refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          hlen]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5]
        omega }

def dupTreeProg : Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => revTransferStmt (Γ := treeStk5Γ) .s0 .s1 id (.sym .sep) id (fun _ o => o) .l0 .l1
  | .l1 => dupRevTransferStmt (Γ := treeStk5Γ) .s1 .s2 .s4 id (.sym .sep) id (.sym .sep)
      id (fun _ o => o) .l1 .l2
  | .l2 => .push .s4 (fun _ => .rbr) (.goto fun _ => .l3)
  | .l3 => revTransferStmt (Γ := treeStk5Γ) .s2 .s1 id (.sym .sep) id (fun _ o => o) .l3 .l4
  | .l4 => revTransferStmt (Γ := treeStk5Γ) .s1 .s4 id (.sym .sep) id (fun _ o => o) .l4 .l5
  | .l5 => .push .s4 (fun _ => .lbr) (.goto fun _ => .l6)
  | _ => .halt

abbrev dupTreeFinTM2 : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := dupTreeProg

noncomputable def PolyComp.dup {α : Type} (ea : TreeEnc α) :
    PolyComp ea (pairEnc ea ea) (fun a => (a, a)) where
  stkAlphabetFin := fun _ => inferInstance
  toTM2 :=
    { tm := dupTreeFinTM2
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.C 4 * Polynomial.X + Polynomial.C 8
      outputsFun := fun a => by
        let u := ea.encode a
        let in0 := List.map (Equiv.refl TreeSym).invFun u
        let out0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc ea ea).encode (a, a))
        have hin0 : in0 = u := List.map_id _
        have hout0 : out0 = (.lbr :: u ++ [.rbr]) ++ u := List.map_id _
        have h0_stk : (initList dupTreeFinTM2 in0).stk .s0 = u := by
          have h1 := initList_stk_eq dupTreeFinTM2 in0
          dsimp only [dupTreeFinTM2] at h1; exact h1.trans hin0
        have hp1 := revTransfer_evals dupTreeProg .s0 .s1 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l0 .l1 rfl
          u none (initList dupTreeFinTM2 in0).stk rfl h0_stk
        have hs1_0 : (initList dupTreeFinTM2 in0).stk .s1 = [] := rfl
        rw [hs1_0, List.append_nil, List.map_id] at hp1
        let S₁ := Function.update (Function.update (initList dupTreeFinTM2 in0).stk .s0 []) .s1
          u.reverse
        have hp2 := dupRevTransfer_evals dupTreeProg .s1 .s2 .s4 (by decide) (by decide)
          (by decide) id (.sym .sep) id (.sym .sep) id (fun _ o => o)
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l1 .l2 rfl
          u.reverse none S₁ rfl (Function.update_self ..)
        have hs2_1 : S₁ .s2 = [] := rfl
        have hs4_1 : S₁ .s4 = [] := rfl
        simp only [hs2_1, hs4_1, List.append_nil, List.map_id, List.reverse_reverse,
          List.length_reverse] at hp2
        let S₂ := Function.update (Function.update (Function.update S₁ .s1 []) .s2 u) .s4 u
        have hp3 : (flip bind dupTreeFinTM2.step)^[1] (some ⟨some .l2, none, S₂⟩) =
            some ⟨some .l3, none, Function.update S₂ .s4 (.rbr :: u)⟩ := by
          change Turing.TM2.step dupTreeProg ⟨some .l2, none, S₂⟩ = _
          have h2 : S₂ .s4 = u := Function.update_self ..
          simp only [Turing.TM2.step, dupTreeProg, Turing.TM2.stepAux, h2]
          rfl
        let S₃ := Function.update S₂ .s4 (.rbr :: u)
        have hS₃_s2 : S₃ .s2 = u := by
          dsimp [S₃, S₂]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self]
        have hp4 := revTransfer_evals dupTreeProg .s2 .s1 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l3 .l4 rfl
          u none S₃ rfl hS₃_s2
        have hS₃_s1 : S₃ .s1 = [] := by
          dsimp [S₃, S₂]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_self]
        rw [hS₃_s1, List.append_nil, List.map_id] at hp4
        let S₄ := Function.update (Function.update S₃ .s2 []) .s1 u.reverse
        have hp5 := revTransfer_evals dupTreeProg .s1 .s4 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l4 .l5 rfl
          u.reverse none S₄ rfl (Function.update_self ..)
        have hS₄_s4 : S₄ .s4 = .rbr :: u := by
          dsimp [S₄, S₃]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self]
        rw [hS₄_s4, List.map_id, List.reverse_reverse, List.length_reverse] at hp5
        let S₅ := Function.update (Function.update S₄ .s1 []) .s4 (u ++ (.rbr :: u))
        have hp6 : (flip bind dupTreeFinTM2.step)^[1] (some ⟨some .l5, none, S₅⟩) =
            some ⟨some .l6, none, (haltList dupTreeFinTM2 out0).stk⟩ := by
          change Turing.TM2.step dupTreeProg ⟨some .l5, none, S₅⟩ = _
          have h5 : S₅ .s4 = u ++ (.rbr :: u) := Function.update_self ..
          simp only [Turing.TM2.step, dupTreeProg, Turing.TM2.stepAux, h5]
          congr 2; funext k
          cases k <;>
            simp [S₅, S₄, S₃, S₂, S₁, dupTreeFinTM2, initList, haltList, Function.update, hout0,
              List.append_assoc]
        let ev1 : EvalsTo dupTreeFinTM2.step (initList dupTreeFinTM2 in0)
            (some ⟨some .l1, none, S₁⟩) := ⟨u.length + 1, hp1⟩
        let ev2 : EvalsTo dupTreeFinTM2.step ⟨some .l1, none, S₁⟩
            (some ⟨some .l2, none, S₂⟩) := ⟨u.length + 1, hp2⟩
        let ev3 : EvalsTo dupTreeFinTM2.step ⟨some .l2, none, S₂⟩
            (some ⟨some .l3, none, S₃⟩) := ⟨1, hp3⟩
        let ev4 : EvalsTo dupTreeFinTM2.step ⟨some .l3, none, S₃⟩
            (some ⟨some .l4, none, S₄⟩) := ⟨u.length + 1, hp4⟩
        let ev5 : EvalsTo dupTreeFinTM2.step ⟨some .l4, none, S₄⟩
            (some ⟨some .l5, none, S₅⟩) := ⟨u.length + 1, hp5⟩
        let ev6 : EvalsTo dupTreeFinTM2.step ⟨some .l5, none, S₅⟩
            (some ⟨some .l6, none, (haltList dupTreeFinTM2 out0).stk⟩) := ⟨1, hp6⟩
        let ev7 : EvalsTo dupTreeFinTM2.step
            ⟨some .l6, none, (haltList dupTreeFinTM2 out0).stk⟩
            (some (haltList dupTreeFinTM2 out0)) := ⟨1, rfl⟩
        refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
          ev1 ev2) ev3) ev4) ev5) ev6) ev7, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6, ev7, u]
        omega }

def swapTreeProg : Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => .pop .s0 (fun _ _ => none) (.goto fun _ => .l1)
  | .l1 => scanBalancedStmt .s0 .s1 .s2 .l1 .l2
  | .l2 => revTransferStmt (Γ := treeStk5Γ) .s0 .s3 id (.sym .sep) id (fun _ o => o) .l2 .l3
  | .l3 => revTransferStmt (Γ := treeStk5Γ) .s1 .s4 id (.sym .sep) id (fun _ o => o) .l3 .l4
  | .l4 => .push .s4 (fun _ => .rbr) (.goto fun _ => .l5)
  | .l5 => revTransferStmt (Γ := treeStk5Γ) .s3 .s4 id (.sym .sep) id (fun _ o => o) .l5 .l6
  | .l6 => .push .s4 (fun _ => .lbr) (.goto fun _ => .l7)
  | .l7 => .halt

abbrev swapTreeFinTM2 : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := swapTreeProg

noncomputable def PolyComp.swap {α β : Type} (ea : TreeEnc α) (eb : TreeEnc β) :
    PolyComp (pairEnc ea eb) (pairEnc eb ea) Prod.swap where
  stkAlphabetFin := fun _ => inferInstance
  toTM2 :=
    { tm := swapTreeFinTM2
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 8
      outputsFun := fun p => by
        let u := ea.encode p.1
        let v := eb.encode p.2
        let in0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc ea eb).encode p)
        let out0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc eb ea).encode p.swap)
        have hin0 : in0 = (.lbr :: u ++ [.rbr]) ++ v := List.map_id _
        have hout0 : out0 = (.lbr :: v ++ [.rbr]) ++ u := List.map_id _
        have h0_stk : (initList swapTreeFinTM2 in0).stk .s0 = (.lbr :: u ++ [.rbr]) ++ v := by
          have h1 := initList_stk_eq swapTreeFinTM2 in0
          dsimp only [swapTreeFinTM2] at h1; exact h1.trans hin0
        have hp1 := splitPair_evals swapTreeProg .s0 .s1 .s2 (by decide) (by decide) (by decide)
          .l0 .l1 .l2 rfl rfl (ea.balanced p.1) v (initList swapTreeFinTM2 in0).stk h0_stk rfl
        have hs1_0 : (initList swapTreeFinTM2 in0).stk .s1 = [] := rfl
        rw [hs1_0, List.append_nil] at hp1
        let S₁ := Function.update
          (Function.update (initList swapTreeFinTM2 in0).stk .s0 v) .s1 u.reverse
        have hS₁_s0 : S₁ .s0 = v := by
          dsimp [S₁]; rw [Function.update_of_ne (by decide), Function.update_self]
        have hp2 := revTransfer_evals swapTreeProg .s0 .s3 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
          v none S₁ rfl hS₁_s0
        have hs3_1 : S₁ .s3 = [] := rfl
        rw [hs3_1, List.append_nil, List.map_id] at hp2
        let S₂ := Function.update (Function.update S₁ .s0 []) .s3 v.reverse
        have hS₂_s1 : S₂ .s1 = u.reverse := by
          dsimp [S₂, S₁]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self]
        have hp3 := revTransfer_evals swapTreeProg .s1 .s4 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l3 .l4 rfl
          u.reverse none S₂ rfl hS₂_s1
        have hs4_2 : S₂ .s4 = [] := rfl
        rw [hs4_2, List.append_nil, List.map_id, List.reverse_reverse,
          List.length_reverse] at hp3
        let S₃ := Function.update (Function.update S₂ .s1 []) .s4 u
        have hp4 : (flip bind swapTreeFinTM2.step)^[1] (some ⟨some .l4, none, S₃⟩) =
            some ⟨some .l5, none, Function.update S₃ .s4 (.rbr :: u)⟩ := by
          change Turing.TM2.step swapTreeProg ⟨some .l4, none, S₃⟩ = _
          have h3 : S₃ .s4 = u := Function.update_self ..
          simp only [Turing.TM2.step, swapTreeProg, Turing.TM2.stepAux, h3]
          rfl
        let S₄ := Function.update S₃ .s4 (.rbr :: u)
        have hS₄_s3 : S₄ .s3 = v.reverse := by
          dsimp [S₄, S₃, S₂]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_self]
        have hp5 := revTransfer_evals swapTreeProg .s3 .s4 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l5 .l6 rfl
          v.reverse none S₄ rfl hS₄_s3
        have hS₄_s4 : S₄ .s4 = .rbr :: u := Function.update_self ..
        rw [hS₄_s4, List.map_id, List.reverse_reverse, List.length_reverse] at hp5
        let S₅ := Function.update (Function.update S₄ .s3 []) .s4 (v ++ (.rbr :: u))
        have hp6 : (flip bind swapTreeFinTM2.step)^[1] (some ⟨some .l6, none, S₅⟩) =
            some ⟨some .l7, none, (haltList swapTreeFinTM2 out0).stk⟩ := by
          change Turing.TM2.step swapTreeProg ⟨some .l6, none, S₅⟩ = _
          have h5 : S₅ .s4 = v ++ (.rbr :: u) := Function.update_self ..
          simp only [Turing.TM2.step, swapTreeProg, Turing.TM2.stepAux, h5]
          congr 2; funext k
          cases k <;>
            simp [S₅, S₄, S₃, S₂, S₁, swapTreeFinTM2, initList, haltList, Function.update, hout0,
              List.append_assoc]
        let ev1 : EvalsTo swapTreeFinTM2.step (initList swapTreeFinTM2 in0)
            (some ⟨some .l2, none, S₁⟩) := ⟨u.length + 2, hp1⟩
        let ev2 : EvalsTo swapTreeFinTM2.step ⟨some .l2, none, S₁⟩
            (some ⟨some .l3, none, S₂⟩) := ⟨v.length + 1, hp2⟩
        let ev3 : EvalsTo swapTreeFinTM2.step ⟨some .l3, none, S₂⟩
            (some ⟨some .l4, none, S₃⟩) := ⟨u.length + 1, hp3⟩
        let ev4 : EvalsTo swapTreeFinTM2.step ⟨some .l4, none, S₃⟩
            (some ⟨some .l5, none, S₄⟩) := ⟨1, hp4⟩
        let ev5 : EvalsTo swapTreeFinTM2.step ⟨some .l5, none, S₄⟩
            (some ⟨some .l6, none, S₅⟩) := ⟨v.length + 1, hp5⟩
        let ev6 : EvalsTo swapTreeFinTM2.step ⟨some .l6, none, S₅⟩
            (some ⟨some .l7, none, (haltList swapTreeFinTM2 out0).stk⟩) := ⟨1, hp6⟩
        let ev7 : EvalsTo swapTreeFinTM2.step
            ⟨some .l7, none, (haltList swapTreeFinTM2 out0).stk⟩
            (some (haltList swapTreeFinTM2 out0)) := ⟨1, rfl⟩
        have hlen : ((pairEnc ea eb).encode p).length = u.length + v.length + 2 := by
          dsimp [pairEnc, u, v]; simp; omega
        refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
          ev1 ev2) ev3) ev4) ev5) ev6) ev7, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          hlen]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6, ev7]
        omega }

/-! ### `mapFst`, `mapSnd`, `pair`, `branchPair`, and `ite` Combinators -/

def mapFstPreProg : Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => .pop .s0 (fun _ _ => none) (.goto fun _ => .l1)
  | .l1 => scanBalancedStmt .s0 .s1 .s2 .l1 .l2
  | .l2 => revTransferStmt (Γ := treeStk5Γ) .s0 .s3 id (.sym .sep) id (fun _ o => o) .l2 .l3
  | _ => .halt

def mapFstProg (tmF : FinTM2) (inF : tmF.Γ tmF.k₀ ≃ TreeSym) (outF : tmF.Γ tmF.k₁ ≃ TreeSym) :
    (Lbl8 ⊕ tmF.Λ ⊕ Lbl8) →
      Turing.TM2.Stmt (sumΓ treeStk5Γ tmF.Γ) (Lbl8 ⊕ tmF.Λ ⊕ Lbl8) (Option TreeSym × tmF.σ)
  | Sum.inl l =>
      embedStmtL (Γ₂ := tmF.Γ) (σ₂ := tmF.σ) Sum.inl (Sum.inr (Sum.inr .l0)) (mapFstPreProg l)
  | Sum.inr (Sum.inl lf) =>
      embedStmtR (Γ₁ := treeStk5Γ) (σ₁ := Option TreeSym)
        (fun l => Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr .l1)) (tmF.m lf)
  | Sum.inr (Sum.inr .l0) =>
      revTransferStmt (Γ := sumΓ treeStk5Γ tmF.Γ)
        (Sum.inl .s1) (Sum.inr tmF.k₀) inF.invFun (inF.invFun (.sym .sep))
        (fun v => v.1.map inF.invFun) (fun v o => (o.map inF.toFun, v.2))
        (Sum.inr (Sum.inr .l0)) (Sum.inr (Sum.inl tmF.main))
  | Sum.inr (Sum.inr .l1) =>
      revTransferStmt (Γ := sumΓ treeStk5Γ tmF.Γ)
        (Sum.inr tmF.k₁) (Sum.inl .s1) outF.toFun (.sym .sep)
        (fun v => v.1) (fun v o => (o, v.2))
        (Sum.inr (Sum.inr .l1)) (Sum.inr (Sum.inr .l2))
  | Sum.inr (Sum.inr .l2) =>
      revTransferStmt (Γ := sumΓ treeStk5Γ tmF.Γ)
        (Sum.inl .s3) (Sum.inl .s4) id (.sym .sep)
        (fun v => v.1) (fun v o => (o, v.2))
        (Sum.inr (Sum.inr .l2)) (Sum.inr (Sum.inr .l3))
  | Sum.inr (Sum.inr .l3) =>
      .push (Sum.inl .s4) (fun _ => .rbr) (.goto fun _ => Sum.inr (Sum.inr .l4))
  | Sum.inr (Sum.inr .l4) =>
      revTransferStmt (Γ := sumΓ treeStk5Γ tmF.Γ)
        (Sum.inl .s1) (Sum.inl .s4) id (.sym .sep)
        (fun v => v.1) (fun v o => (o, v.2))
        (Sum.inr (Sum.inr .l4)) (Sum.inr (Sum.inr .l5))
  | Sum.inr (Sum.inr .l5) =>
      .push (Sum.inl .s4) (fun _ => .lbr) (.goto fun _ => Sum.inr (Sum.inr .l6))
  | Sum.inr (Sum.inr _) => .halt

abbrev mapFstFinTM2 (tmF : FinTM2) (inF : tmF.Γ tmF.k₀ ≃ TreeSym)
    (outF : tmF.Γ tmF.k₁ ≃ TreeSym) : FinTM2 :=
  letI : DecidableEq tmF.K := tmF.kDecidableEq
  letI : Fintype tmF.K := tmF.kFin
  letI : Fintype tmF.Λ := tmF.ΛFin
  letI : Fintype tmF.σ := tmF.σFin
  let Γ_all : (Stk5 ⊕ tmF.K) → Type := sumΓ treeStk5Γ tmF.Γ
  letI : Fintype (Γ_all (Sum.inl .s0)) := inferInstance
  { K := Stk5 ⊕ tmF.K
    k₀ := Sum.inl .s0
    k₁ := Sum.inl .s4
    Γ := Γ_all
    Λ := Lbl8 ⊕ tmF.Λ ⊕ Lbl8
    main := Sum.inl .l0
    σ := Option TreeSym × tmF.σ
    initialState := (none, tmF.initialState)
    m := mapFstProg tmF inF outF }

noncomputable def PolyComp.mapFst {α β γ : Type} {ea : TreeEnc α} {ec : TreeEnc γ}
    {f : α → γ} (hf : PolyComp ea ec f) (eb : TreeEnc β) :
    PolyComp (pairEnc ea eb) (pairEnc ec eb) (fun p => (f p.1, p.2)) where
  stkAlphabetFin := sumΓFintype (fun _ => inferInstance) hf.stkAlphabetFin
  toTM2 :=
    { tm := mapFstFinTM2 hf.toTM2.tm hf.toTM2.inputAlphabet hf.toTM2.outputAlphabet
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * outLenPoly hf.toTM2 +
        hf.toTM2.time + Polynomial.C 12
      outputsFun := fun p => by
        let tmF := hf.toTM2.tm
        let inF := hf.toTM2.inputAlphabet
        let outF := hf.toTM2.outputAlphabet
        let _ : DecidableEq tmF.K := tmF.kDecidableEq
        let tm := mapFstFinTM2 tmF inF outF
        let prog := mapFstProg tmF inF outF
        let u := ea.encode p.1
        let v := eb.encode p.2
        let w := ec.encode (f p.1)
        let in0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc ea eb).encode p)
        let out0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc ec eb).encode (f p.1, p.2))
        have hin0 : in0 = (.lbr :: u ++ [.rbr]) ++ v := List.map_id _
        have hout0 : out0 = (.lbr :: w ++ [.rbr]) ++ v := List.map_id _
        let emptyR : ∀ k : tmF.K, List (tmF.Γ k) := fun _ => []
        let S_loc0 : Stk5 → List TreeSym := Function.update (fun _ => []) .s0 in0
        have hinit_stk : (initList tm in0).stk = sumStk S_loc0 emptyR := by
          funext k
          rcases k with k₁ | k₂
          · cases k₁ <;> simp [tm, mapFstFinTM2, initList, sumStk, S_loc0]
          · simp [tm, mapFstFinTM2, initList, sumStk, emptyR]
        -- Phase A: local split + save `v.reverse` onto `.s3`, lifted via `iterate_embedStmtL`.
        have hloc1 := splitPair_evals mapFstPreProg .s0 .s1 .s2 (by decide) (by decide)
          (by decide) .l0 .l1 .l2 rfl rfl (ea.balanced p.1) v S_loc0
          (by dsimp [S_loc0, u] at hin0 ⊢; rw [Function.update_self, hin0]) rfl
        have hloc1_s1 : S_loc0 .s1 = [] := rfl
        rw [hloc1_s1, List.append_nil] at hloc1
        let S_loc1 := Function.update (Function.update S_loc0 .s0 v) .s1 u.reverse
        have hloc2 := revTransfer_evals mapFstPreProg .s0 .s3 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
          v none S_loc1 rfl
          (by dsimp [S_loc1]; rw [Function.update_of_ne (by decide), Function.update_self])
        have hloc1_s3 : S_loc1 .s3 = [] := rfl
        rw [hloc1_s3, List.append_nil, List.map_id] at hloc2
        let S_loc2 := Function.update (Function.update S_loc1 .s0 []) .s3 v.reverse
        have hloc_tot := iterate_step_trans _ hloc1 hloc2
        have hpA0 := iterate_embedStmtL mapFstPreProg prog Sum.inl (Sum.inr (Sum.inr .l0))
          (fun _ => rfl) ((u.length + 2) + (v.length + 1)) .l0 .l3 none none S_loc0 S_loc2
          tmF.initialState emptyR hloc_tot
        have hpA_halt : (flip bind (Turing.TM2.step prog))^[1]
            (some ⟨some (Sum.inl .l3), (none, tmF.initialState), sumStk S_loc2 emptyR⟩) =
            some ⟨some (Sum.inr (Sum.inr .l0)), (none, tmF.initialState),
              sumStk S_loc2 emptyR⟩ := rfl
        -- Phase B: transfer `Sum.inl .s1` (`u.reverse`) -> `Sum.inr tmF.k₀`.
        have hpB := revTransfer_evals prog (Sum.inl .s1) (Sum.inr tmF.k₀) (by simp)
          inF.invFun (inF.invFun (.sym .sep))
          (fun st => st.1.map inF.invFun) (fun st o => (o.map inF.toFun, st.2))
          (fun _ o => by cases o <;> simp) (fun _ _ _ => rfl)
          (fun ⟨o, _⟩ => by cases o <;> simp)
          (Sum.inr (Sum.inr .l0)) (Sum.inr (Sum.inl tmF.main)) rfl
          u.reverse (none, tmF.initialState) (sumStk S_loc2 emptyR) rfl
          (by dsimp [sumStk, S_loc2, S_loc1]
              rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                Function.update_self])
        have hk0_empty : (sumStk S_loc2 emptyR) (Sum.inr tmF.k₀) = [] := rfl
        let uF := u.map inF.invFun
        have huF_rev : (u.reverse.map inF.invFun).reverse = uF := by
          rw [← List.map_reverse, List.reverse_reverse]
        rw [hk0_empty, List.append_nil, List.length_reverse, huF_rev] at hpB
        let S_locB : Stk5 → List TreeSym := Function.update (fun _ => []) .s3 v.reverse
        have hstkB : Function.update
            (Function.update (sumStk S_loc2 emptyR) (Sum.inl .s1) [])
            (Sum.inr tmF.k₀) uF = sumStk S_locB (initList tmF uF).stk := by
          funext k
          rcases k with k₁ | k₂
          · cases k₁ <;> simp [S_locB, S_loc2, S_loc1, S_loc0, sumStk, Function.update]
          · by_cases hk : k₂ = tmF.k₀
            · subst hk; simp [sumStk, initList, Function.update]
            · have hne : (Sum.inr k₂ : Stk5 ⊕ tmF.K) ≠ Sum.inr tmF.k₀ := by simp [hk]
              simp [sumStk, emptyR, Function.update, hne, initList_stk_ne tmF uF hk]
        rw [hstkB] at hpB
        -- Phase C: simulate `tmF` via `evalsTo_embedStmtR`.
        have outRun := hf.toTM2.outputsFun p.1
        let wF := w.map outF.invFun
        have hpC := evalsTo_embedStmtR tmF prog (fun l => Sum.inr (Sum.inl l))
          (Sum.inr (Sum.inr .l1)) (fun _ => rfl) outRun.steps
          (initList tmF uF) (haltList tmF wF) none S_locB rfl outRun.evals_in_steps
        -- Phase D: transfer `Sum.inr tmF.k₁` (`wF`) -> `Sum.inl .s1` (`w.reverse`).
        have hpD := revTransfer_evals prog (Sum.inr tmF.k₁) (Sum.inl .s1) (by simp)
          outF.toFun (.sym .sep) (fun st => st.1) (fun st o => (o, st.2))
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _⟩ => rfl)
          (Sum.inr (Sum.inr .l1)) (Sum.inr (Sum.inr .l2)) rfl
          wF (none, tmF.initialState) (sumStk S_locB (haltList tmF wF).stk) rfl
          (by simp [sumStk])
        have hwF_map : wF.map outF.toFun = w := by simp [wF, List.map_map, Function.comp_def]
        have hs1_C : (sumStk S_locB (haltList tmF wF).stk) (Sum.inl .s1) = [] := rfl
        rw [hs1_C, List.append_nil, hwF_map, show wF.length = w.length by simp [wF]] at hpD
        let S_locD : Stk5 → List TreeSym :=
          Function.update (Function.update (fun _ => []) .s3 v.reverse) .s1 w.reverse
        have hstkD : Function.update
            (Function.update (sumStk S_locB (haltList tmF wF).stk) (Sum.inr tmF.k₁) [])
            (Sum.inl .s1) w.reverse = sumStk S_locD emptyR := by
          funext k
          rcases k with k₁ | k₂
          · cases k₁ <;> simp [S_locD, S_locB, sumStk, Function.update]
          · by_cases hk : k₂ = tmF.k₁
            · subst hk; simp [sumStk, emptyR, Function.update]
            · have hne : (Sum.inr k₂ : Stk5 ⊕ tmF.K) ≠ Sum.inr tmF.k₁ := by simp [hk]
              simp [sumStk, emptyR, Function.update, hne, haltList_stk_ne tmF wF hk]
        rw [hstkD] at hpD
        -- Phase E: assemble `(.lbr :: w ++ [.rbr]) ++ v` onto `Sum.inl .s4`.
        have hpE1 := revTransfer_evals prog (Sum.inl .s3) (Sum.inl .s4) (by simp)
          id (.sym .sep) (fun st => st.1) (fun st o => (o, st.2))
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _⟩ => rfl)
          (Sum.inr (Sum.inr .l2)) (Sum.inr (Sum.inr .l3)) rfl
          v.reverse (none, tmF.initialState) (sumStk S_locD emptyR) rfl
          (by dsimp [sumStk, S_locD]; rw [Function.update_of_ne (by decide), Function.update_self])
        have hs4_D : (sumStk S_locD emptyR) (Sum.inl .s4) = [] := rfl
        rw [hs4_D, List.append_nil, List.map_id, List.reverse_reverse,
          List.length_reverse] at hpE1
        let S_E1 := Function.update
          (Function.update (sumStk S_locD emptyR) (Sum.inl .s3) []) (Sum.inl .s4) v
        have hpE2 : (flip bind (Turing.TM2.step prog))^[1]
            (some ⟨some (Sum.inr (Sum.inr .l3)), (none, tmF.initialState), S_E1⟩) =
            some ⟨some (Sum.inr (Sum.inr .l4)), (none, tmF.initialState),
              Function.update S_E1 (Sum.inl .s4) (.rbr :: v)⟩ := by
          change Turing.TM2.step prog
            ⟨some (Sum.inr (Sum.inr .l3)), (none, tmF.initialState), S_E1⟩ = _
          have hv4 : S_E1 (Sum.inl .s4) = v := Function.update_self ..
          simp [Turing.TM2.step, prog, mapFstProg, Turing.TM2.stepAux, hv4]
        let S_E2 := Function.update S_E1 (Sum.inl .s4) (.rbr :: v)
        have hpE3 := revTransfer_evals prog (Sum.inl .s1) (Sum.inl .s4) (by simp)
          id (.sym .sep) (fun st => st.1) (fun st o => (o, st.2))
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _⟩ => rfl)
          (Sum.inr (Sum.inr .l4)) (Sum.inr (Sum.inr .l5)) rfl
          w.reverse (none, tmF.initialState) S_E2 rfl
          (by dsimp [S_E2, S_E1, S_locD]
              rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
                Function.update_of_ne (by simp), sumStk_inl, Function.update_self])
        have hSE2_s4 : S_E2 (Sum.inl .s4) = .rbr :: v := Function.update_self ..
        rw [hSE2_s4, List.map_id, List.reverse_reverse, List.length_reverse] at hpE3
        let S_E3 := Function.update (Function.update S_E2 (Sum.inl .s1) [])
          (Sum.inl .s4) (w ++ (.rbr :: v))
        have hpE4 : (flip bind (Turing.TM2.step prog))^[1]
            (some ⟨some (Sum.inr (Sum.inr .l5)), (none, tmF.initialState), S_E3⟩) =
            some ⟨some (Sum.inr (Sum.inr .l6)), (none, tmF.initialState),
              (haltList tm out0).stk⟩ := by
          change Turing.TM2.step prog
            ⟨some (Sum.inr (Sum.inr .l5)), (none, tmF.initialState), S_E3⟩ = _
          have hw4 : S_E3 (Sum.inl .s4) = w ++ (.rbr :: v) := Function.update_self ..
          simp only [Turing.TM2.step, prog, mapFstProg, Turing.TM2.stepAux, hw4]
          congr 2; funext k
          rcases k with k₁ | k₂
          · cases k₁ <;>
              simp [S_E3, S_E2, S_E1, S_locD, tm, mapFstFinTM2, haltList,
                Function.update, hout0, List.append_assoc]
          · simp [S_E3, S_E2, S_E1, emptyR, tm, mapFstFinTM2, haltList, Function.update]
        have hpA_init := (congrArg
          (fun S => (flip bind (Turing.TM2.step prog))^[u.length + 2 + (v.length + 1)]
            (some ⟨some (Sum.inl .l0), (none, tmF.initialState), S⟩))
          hinit_stk).trans hpA0
        let evA0 : EvalsTo tm.step (initList tm in0)
            (some ⟨some (Sum.inl .l3), (none, tmF.initialState), sumStk S_loc2 emptyR⟩) :=
          ⟨(u.length + 2) + (v.length + 1), hpA_init⟩
        let evA1 : EvalsTo tm.step
            ⟨some (Sum.inl .l3), (none, tmF.initialState), sumStk S_loc2 emptyR⟩
            (some ⟨some (Sum.inr (Sum.inr .l0)), (none, tmF.initialState),
              sumStk S_loc2 emptyR⟩) := ⟨1, hpA_halt⟩
        let evB : EvalsTo tm.step
            ⟨some (Sum.inr (Sum.inr .l0)), (none, tmF.initialState), sumStk S_loc2 emptyR⟩
            (some ⟨some (Sum.inr (Sum.inl tmF.main)), (none, tmF.initialState),
              sumStk S_locB (initList tmF uF).stk⟩) := ⟨u.length + 1, hpB⟩
        let evC : EvalsTo tm.step
            ⟨some (Sum.inr (Sum.inl tmF.main)), (none, tmF.initialState),
              sumStk S_locB (initList tmF uF).stk⟩
            (some ⟨some (Sum.inr (Sum.inr .l1)), (none, tmF.initialState),
              sumStk S_locB (haltList tmF wF).stk⟩) := ⟨outRun.steps, hpC⟩
        let evD : EvalsTo tm.step
            ⟨some (Sum.inr (Sum.inr .l1)), (none, tmF.initialState),
              sumStk S_locB (haltList tmF wF).stk⟩
            (some ⟨some (Sum.inr (Sum.inr .l2)), (none, tmF.initialState),
              sumStk S_locD emptyR⟩) := ⟨w.length + 1, hpD⟩
        let evE1 : EvalsTo tm.step
            ⟨some (Sum.inr (Sum.inr .l2)), (none, tmF.initialState), sumStk S_locD emptyR⟩
            (some ⟨some (Sum.inr (Sum.inr .l3)), (none, tmF.initialState), S_E1⟩) :=
          ⟨v.length + 1, hpE1⟩
        let evE2 : EvalsTo tm.step
            ⟨some (Sum.inr (Sum.inr .l3)), (none, tmF.initialState), S_E1⟩
            (some ⟨some (Sum.inr (Sum.inr .l4)), (none, tmF.initialState), S_E2⟩) := ⟨1, hpE2⟩
        let evE3 : EvalsTo tm.step
            ⟨some (Sum.inr (Sum.inr .l4)), (none, tmF.initialState), S_E2⟩
            (some ⟨some (Sum.inr (Sum.inr .l5)), (none, tmF.initialState), S_E3⟩) :=
          ⟨w.length + 1, hpE3⟩
        let evE4 : EvalsTo tm.step
            ⟨some (Sum.inr (Sum.inr .l5)), (none, tmF.initialState), S_E3⟩
            (some ⟨some (Sum.inr (Sum.inr .l6)), (none, tmF.initialState),
              (haltList tm out0).stk⟩) := ⟨1, hpE4⟩
        let evEnd : EvalsTo tm.step
            ⟨some (Sum.inr (Sum.inr .l6)), (none, tmF.initialState), (haltList tm out0).stk⟩
            (some (haltList tm out0)) := ⟨1, rfl⟩
        let evAll := evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
          (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq evA0 evA1) evB) evC) evD)
          evE1) evE2) evE3) evE4) evEnd
        have hL : ((pairEnc ea eb).encode p).length = u.length + v.length + 2 := by
          dsimp [pairEnc, u, v]; simp; omega
        have hu_le : u.length ≤ ((pairEnc ea eb).encode p).length := by omega
        have hw_le : w.length ≤ (outLenPoly hf.toTM2).eval ((pairEnc ea eb).encode p).length :=
          le_trans (tm2ComputableInPolyTime_output_length_le hf.toTM2 p.1)
            (poly_eval_mono (outLenPoly hf.toTM2) hu_le)
        have hstepsF : outRun.steps ≤ hf.toTM2.time.eval ((pairEnc ea eb).encode p).length :=
          le_trans outRun.steps_le_m (poly_eval_mono hf.toTM2.time hu_le)
        refine ⟨evAll, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [evAll, evalsTo_seq, EvalsTo.trans, evA0, evA1, evB, evC, evD,
          evE1, evE2, evE3, evE4, evEnd]
        omega }

noncomputable def PolyComp.mapSnd {α β δ : Type} (ea : TreeEnc α) {eb : TreeEnc β}
    {ed : TreeEnc δ} {g : β → δ} (hg : PolyComp eb ed g) :
    PolyComp (pairEnc ea eb) (pairEnc ea ed) (fun p => (p.1, g p.2)) :=
  PolyComp.congr (fun _ => rfl)
    ((PolyComp.swap ea eb).seq ((PolyComp.mapFst hg ea).seq (PolyComp.swap ed ea)))

noncomputable def PolyComp.pair {α β γ : Type} {ea : TreeEnc α} {eb : TreeEnc β}
    {ec : TreeEnc γ} {f : α → β} {g : α → γ}
    (hf : PolyComp ea eb f) (hg : PolyComp ea ec g) :
    PolyComp ea (pairEnc eb ec) (fun a => (f a, g a)) :=
  PolyComp.congr (fun _ => rfl)
    ((PolyComp.dup ea).seq ((PolyComp.mapFst hf ea).seq (PolyComp.mapSnd eb hg)))

lemma evalsTo_embedStmtL_R (sub : FinTM2)
    {K₁ K₃ : Type} [DecidableEq K₁] [DecidableEq K₃]
    {Γ₁ : K₁ → Type} {Γ₃ : K₃ → Type} {Λ σ₁ σ₃ : Type}
    (M : Λ → Turing.TM2.Stmt (sumΓ (sumΓ Γ₁ sub.Γ) Γ₃) Λ ((σ₁ × sub.σ) × σ₃))
    (injΛ : sub.Λ → Λ) (doneΛ : Λ)
    (hM : ∀ l : sub.Λ, M (injΛ l) =
      embedStmtL (Γ₂ := Γ₃) (σ₂ := σ₃) id doneΛ
        (embedStmtR (Γ₁ := Γ₁) (σ₁ := σ₁) injΛ doneΛ (sub.m l))) :
    ∀ (n : ℕ) (c c_end : Turing.TM2.Cfg sub.Γ sub.Λ sub.σ)
      (v₁ : σ₁) (v₃ : σ₃) (S₁ : ∀ k, List (Γ₁ k)) (S₃ : ∀ k, List (Γ₃ k)),
      c_end.l = none →
      (flip bind (Turing.TM2.step sub.m))^[n] (some c) = some c_end →
      (flip bind (Turing.TM2.step M))^[n]
        (some { l := Option.casesOn c.l (some doneΛ) (fun l => some (injΛ l))
                var := ((v₁, c.var), v₃)
                stk := sumStk (sumStk S₁ c.stk) S₃ }) =
      some { l := some doneΛ, var := ((v₁, c_end.var), v₃),
             stk := sumStk (sumStk S₁ c_end.stk) S₃ }
  | 0, c, c_end, v₁, v₃, S₁, S₃, hend, h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp [hend]
  | n + 1, ⟨none, v₂, S₂⟩, c_end, v₁, v₃, S₁, S₃, _, h => by
      let _ := sub.kDecidableEq
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      have hnone : Turing.TM2.step sub.m ⟨none, v₂, S₂⟩ = none := rfl
      rw [hnone, iterate_flip_bind_none] at h
      cases h
  | n + 1, ⟨some l, v₂, S₂⟩, c_end, v₁, v₃, S₁, S₃, hend, h => by
      let _ := sub.kDecidableEq
      rw [Function.iterate_succ_apply, flip_bind_some] at h
      have hstep : Turing.TM2.step sub.m ⟨some l, v₂, S₂⟩ =
          some (Turing.TM2.stepAux (sub.m l) v₂ S₂) := rfl
      rw [hstep] at h
      rw [Function.iterate_succ_apply, flip_bind_some]
      dsimp only [Turing.TM2.step]
      rcases haux : Turing.TM2.stepAux (sub.m l) v₂ S₂ with ⟨ol, vn, Sn⟩
      rw [haux] at h
      rw [hM l, stepAux_embedStmtL (Γ₂ := Γ₃) (σ₂ := σ₃) id doneΛ _
            (v₁, v₂) v₃ (sumStk S₁ S₂) S₃,
          stepAux_embedStmtR (Γ₁ := Γ₁) (σ₁ := σ₁) injΛ doneΛ (sub.m l) v₁ v₂ S₁ S₂,
          haux]
      cases ol <;>
        exact evalsTo_embedStmtL_R sub M injΛ doneΛ hM n _ c_end v₁ v₃ S₁ S₃ hend h

inductive BranchLbl : Type
  | dispatch | t0 | t1 | t2 | t3 | f0 | f1 | f2 | f3 | done
  deriving DecidableEq

instance : Fintype BranchLbl where
  elems := {.dispatch, .t0, .t1, .t2, .t3, .f0, .f1, .f2, .f3, .done}
  complete x := by cases x <;> simp

def branchPairProg (tmT tmF : FinTM2)
    (inT : tmT.Γ tmT.k₀ ≃ TreeSym) (outT : tmT.Γ tmT.k₁ ≃ TreeSym)
    (inF : tmF.Γ tmF.k₀ ≃ TreeSym) (outF : tmF.Γ tmF.k₁ ≃ TreeSym) :
    (BranchLbl ⊕ tmT.Λ ⊕ tmF.Λ) →
      Turing.TM2.Stmt (sumΓ (sumΓ treeStk5Γ tmT.Γ) tmF.Γ)
        (BranchLbl ⊕ tmT.Λ ⊕ tmF.Λ) ((Option TreeSym × tmT.σ) × tmF.σ)
  | Sum.inl .dispatch =>
      let k0 : (Stk5 ⊕ tmT.K) ⊕ tmF.K := Sum.inl (Sum.inl .s0)
      .pop k0 (fun v _ => v)
        (.pop k0 (fun v x => ((x, v.1.2), v.2))
          (.branch (fun v => decide (v.1.1 = some .rbr))
            (.load (fun v => ((none, v.1.2), v.2)) (.goto fun _ => Sum.inl .f0))
            (.pop k0 (fun v _ => ((none, v.1.2), v.2)) (.goto fun _ => Sum.inl .t0))))
  | Sum.inl .t0 =>
      revTransferStmt (Γ := sumΓ (sumΓ treeStk5Γ tmT.Γ) tmF.Γ)
        (Sum.inl (Sum.inl .s0)) (Sum.inl (Sum.inl .s1)) id (.sym .sep)
        (fun v => v.1.1) (fun v o => ((o, v.1.2), v.2))
        (Sum.inl .t0) (Sum.inl .t1)
  | Sum.inl .t1 =>
      revTransferStmt (Γ := sumΓ (sumΓ treeStk5Γ tmT.Γ) tmF.Γ)
        (Sum.inl (Sum.inl .s1)) (Sum.inl (Sum.inr tmT.k₀)) inT.invFun (inT.invFun (.sym .sep))
        (fun v => v.1.1.map inT.invFun) (fun v o => ((o.map inT.toFun, v.1.2), v.2))
        (Sum.inl .t1) (Sum.inr (Sum.inl tmT.main))
  | Sum.inr (Sum.inl lt) =>
      embedStmtL (Γ₂ := tmF.Γ) (σ₂ := tmF.σ) id (Sum.inl .t2)
        (embedStmtR (Γ₁ := treeStk5Γ) (σ₁ := Option TreeSym)
          (fun l => Sum.inr (Sum.inl l)) (Sum.inl .t2) (tmT.m lt))
  | Sum.inl .t2 =>
      revTransferStmt (Γ := sumΓ (sumΓ treeStk5Γ tmT.Γ) tmF.Γ)
        (Sum.inl (Sum.inr tmT.k₁)) (Sum.inl (Sum.inl .s1)) outT.toFun (.sym .sep)
        (fun v => v.1.1) (fun v o => ((o, v.1.2), v.2))
        (Sum.inl .t2) (Sum.inl .t3)
  | Sum.inl .t3 =>
      revTransferStmt (Γ := sumΓ (sumΓ treeStk5Γ tmT.Γ) tmF.Γ)
        (Sum.inl (Sum.inl .s1)) (Sum.inl (Sum.inl .s4)) id (.sym .sep)
        (fun v => v.1.1) (fun v o => ((o, v.1.2), v.2))
        (Sum.inl .t3) (Sum.inl .done)
  | Sum.inl .f0 =>
      revTransferStmt (Γ := sumΓ (sumΓ treeStk5Γ tmT.Γ) tmF.Γ)
        (Sum.inl (Sum.inl .s0)) (Sum.inl (Sum.inl .s1)) id (.sym .sep)
        (fun v => v.1.1) (fun v o => ((o, v.1.2), v.2))
        (Sum.inl .f0) (Sum.inl .f1)
  | Sum.inl .f1 =>
      revTransferStmt (Γ := sumΓ (sumΓ treeStk5Γ tmT.Γ) tmF.Γ)
        (Sum.inl (Sum.inl .s1)) (Sum.inr tmF.k₀) inF.invFun (inF.invFun (.sym .sep))
        (fun v => v.1.1.map inF.invFun) (fun v o => ((o.map inF.toFun, v.1.2), v.2))
        (Sum.inl .f1) (Sum.inr (Sum.inr tmF.main))
  | Sum.inr (Sum.inr lf) =>
      embedStmtR (Γ₁ := sumΓ treeStk5Γ tmT.Γ) (σ₁ := Option TreeSym × tmT.σ)
        (fun l => Sum.inr (Sum.inr l)) (Sum.inl .f2) (tmF.m lf)
  | Sum.inl .f2 =>
      revTransferStmt (Γ := sumΓ (sumΓ treeStk5Γ tmT.Γ) tmF.Γ)
        (Sum.inr tmF.k₁) (Sum.inl (Sum.inl .s1)) outF.toFun (.sym .sep)
        (fun v => v.1.1) (fun v o => ((o, v.1.2), v.2))
        (Sum.inl .f2) (Sum.inl .f3)
  | Sum.inl .f3 =>
      revTransferStmt (Γ := sumΓ (sumΓ treeStk5Γ tmT.Γ) tmF.Γ)
        (Sum.inl (Sum.inl .s1)) (Sum.inl (Sum.inl .s4)) id (.sym .sep)
        (fun v => v.1.1) (fun v o => ((o, v.1.2), v.2))
        (Sum.inl .f3) (Sum.inl .done)
  | Sum.inl .done => .halt

abbrev branchPairFinTM2 (tmT tmF : FinTM2)
    (inT : tmT.Γ tmT.k₀ ≃ TreeSym) (outT : tmT.Γ tmT.k₁ ≃ TreeSym)
    (inF : tmF.Γ tmF.k₀ ≃ TreeSym) (outF : tmF.Γ tmF.k₁ ≃ TreeSym) : FinTM2 :=
  letI : DecidableEq tmT.K := tmT.kDecidableEq
  letI : Fintype tmT.K := tmT.kFin
  letI : Fintype tmT.Λ := tmT.ΛFin
  letI : Fintype tmT.σ := tmT.σFin
  letI : DecidableEq tmF.K := tmF.kDecidableEq
  letI : Fintype tmF.K := tmF.kFin
  letI : Fintype tmF.Λ := tmF.ΛFin
  letI : Fintype tmF.σ := tmF.σFin
  let Γ_all : ((Stk5 ⊕ tmT.K) ⊕ tmF.K) → Type := sumΓ (sumΓ treeStk5Γ tmT.Γ) tmF.Γ
  letI : Fintype (Γ_all (Sum.inl (Sum.inl .s0))) := inferInstance
  { K := (Stk5 ⊕ tmT.K) ⊕ tmF.K
    k₀ := Sum.inl (Sum.inl .s0)
    k₁ := Sum.inl (Sum.inl .s4)
    Γ := Γ_all
    Λ := BranchLbl ⊕ tmT.Λ ⊕ tmF.Λ
    main := Sum.inl .dispatch
    σ := (Option TreeSym × tmT.σ) × tmF.σ
    initialState := ((none, tmT.initialState), tmF.initialState)
    m := branchPairProg tmT tmF inT outT inF outF }

noncomputable def PolyComp.branchPair {α β : Type} {ea : TreeEnc α} {eb : TreeEnc β}
    {fT fF : α → β} (ht : PolyComp ea eb fT) (hf : PolyComp ea eb fF) :
    PolyComp (pairEnc boolEnc ea) eb (fun p => if p.1 then fT p.2 else fF p.2) where
  stkAlphabetFin :=
    sumΓFintype (sumΓFintype (fun _ => inferInstance) ht.stkAlphabetFin) hf.stkAlphabetFin
  toTM2 :=
    { tm := branchPairFinTM2 ht.toTM2.tm hf.toTM2.tm
              ht.toTM2.inputAlphabet ht.toTM2.outputAlphabet
              hf.toTM2.inputAlphabet hf.toTM2.outputAlphabet
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.C 2 * Polynomial.X +
        Polynomial.C 2 * outLenPoly ht.toTM2 + ht.toTM2.time +
        Polynomial.C 2 * outLenPoly hf.toTM2 + hf.toTM2.time + Polynomial.C 10
      outputsFun := fun p => by
        let tmT := ht.toTM2.tm
        let tmF := hf.toTM2.tm
        let inT := ht.toTM2.inputAlphabet
        let outT := ht.toTM2.outputAlphabet
        let inF := hf.toTM2.inputAlphabet
        let outF := hf.toTM2.outputAlphabet
        let _ : DecidableEq tmT.K := tmT.kDecidableEq
        let _ : DecidableEq tmF.K := tmF.kDecidableEq
        let tm := branchPairFinTM2 tmT tmF inT outT inF outF
        let prog := branchPairProg tmT tmF inT outT inF outF
        let u := ea.encode p.2
        let in0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc boolEnc ea).encode p)
        let emptyLoc : Stk5 → List TreeSym := fun _ => []
        let emptyT : ∀ k : tmT.K, List (tmT.Γ k) := fun _ => []
        let emptyF : ∀ k : tmF.K, List (tmF.Γ k) := fun _ => []
        let vInit : (Option TreeSym × tmT.σ) × tmF.σ :=
          ((none, tmT.initialState), tmF.initialState)
        have hu_le : u.length ≤ ((pairEnc boolEnc ea).encode p).length := by
          dsimp [pairEnc, u]; simp; omega
        let S_init := sumStk (sumStk (Function.update emptyLoc .s0 in0) emptyT) emptyF
        have hinit_stk : (initList tm in0).stk = S_init := by
          funext k
          rcases k with (k₁ | k₂) | k₃
          · cases k₁ <;> simp [S_init, emptyLoc, sumStk, tm, branchPairFinTM2, initList]
          · simp [S_init, emptyT, sumStk, tm, branchPairFinTM2, initList]
          · simp [S_init, emptyF, tm, branchPairFinTM2, initList]
        have hinit_cfg : initList tm in0 = ⟨some (Sum.inl .dispatch), vInit, S_init⟩ := by
          cases h : initList tm in0
          have hl : (initList tm in0).l = some (Sum.inl .dispatch) := rfl
          have hv : (initList tm in0).var = vInit := rfl
          rw [h] at hl hv hinit_stk
          dsimp only at hl hv hinit_stk
          subst hl hv hinit_stk; rfl
        rcases p with ⟨b, a⟩
        cases b with
        | false =>
            dsimp only [u] at hu_le ⊢
            let w := eb.encode (fF a)
            let out0 := List.map (Equiv.refl TreeSym).invFun w
            have hin0 : in0 = .lbr :: .rbr :: ea.encode a := List.map_id _
            have hout0 : out0 = w := List.map_id _
            let S₀ := sumStk (sumStk (Function.update emptyLoc .s0 (ea.encode a)) emptyT) emptyF
            have hp0 : (flip bind (Turing.TM2.step prog))^[1] (some (initList tm in0)) =
                some ⟨some (Sum.inl .f0), vInit, S₀⟩ := by
              rw [hinit_cfg]
              change Turing.TM2.step prog ⟨some (Sum.inl .dispatch), vInit, S_init⟩ = _
              have hs0 : S_init (Sum.inl (Sum.inl .s0)) = .lbr :: .rbr :: ea.encode a := by
                simp [S_init, sumStk, hin0]
              simp only [Turing.TM2.step, prog, branchPairProg, Turing.TM2.stepAux, hs0,
                List.tail_cons]
              have htail1 : Function.update S_init (Sum.inl (Sum.inl .s0))
                  (.rbr :: ea.encode a) (Sum.inl (Sum.inl .s0)) = .rbr :: ea.encode a :=
                Function.update_self ..
              rw [htail1]
              simp only [List.head?_cons, List.tail_cons, decide_true, cond]
              congr 2; funext k
              rcases k with (k₁ | k₂) | k₃
              · cases k₁ <;> simp [S_init, S₀, emptyLoc, sumStk, Function.update]
              · simp [S_init, S₀, emptyT, sumStk, Function.update]
              · simp [S_init, S₀, emptyF, Function.update]
            have hp1 := revTransfer_evals prog (Sum.inl (Sum.inl .s0)) (Sum.inl (Sum.inl .s1))
              (by simp) id (.sym .sep) (fun st => st.1.1) (fun st o => ((o, st.1.2), st.2))
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl)
              (Sum.inl .f0) (Sum.inl .f1) rfl (ea.encode a) vInit S₀ rfl (by simp [S₀, sumStk])
            have hs1_0 : S₀ (Sum.inl (Sum.inl .s1)) = [] := rfl
            rw [hs1_0, List.append_nil, List.map_id] at hp1
            let S₁ := Function.update (Function.update S₀ (Sum.inl (Sum.inl .s0)) [])
              (Sum.inl (Sum.inl .s1)) (ea.encode a).reverse
            let uF := (ea.encode a).map inF.invFun
            have hp2 := revTransfer_evals prog (Sum.inl (Sum.inl .s1)) (Sum.inr tmF.k₀)
              (by simp) inF.invFun (inF.invFun (.sym .sep))
              (fun st => st.1.1.map inF.invFun) (fun st o => ((o.map inF.toFun, st.1.2), st.2))
              (fun _ o => by cases o <;> simp) (fun _ _ _ => rfl)
              (fun ⟨⟨o, _⟩, _⟩ => by cases o <;> simp)
              (Sum.inl .f1) (Sum.inr (Sum.inr tmF.main)) rfl
              (ea.encode a).reverse vInit S₁ rfl (Function.update_self ..)
            have hF0_1 : S₁ (Sum.inr tmF.k₀) = [] := by
              dsimp [S₁, S₀]
              rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
            have huF_rev : ((ea.encode a).reverse.map inF.invFun).reverse = uF := by
              rw [← List.map_reverse, List.reverse_reverse]
            rw [hF0_1, List.append_nil, List.length_reverse, huF_rev] at hp2
            have hstk2 : Function.update (Function.update S₁ (Sum.inl (Sum.inl .s1)) [])
                (Sum.inr tmF.k₀) uF = sumStk (sumStk emptyLoc emptyT) (initList tmF uF).stk := by
              funext k
              rcases k with (k₁ | k₂) | k₃
              · cases k₁ <;> simp [S₁, S₀, emptyLoc, sumStk, Function.update]
              · simp [S₁, S₀, emptyT, sumStk, Function.update]
              · by_cases hk : k₃ = tmF.k₀
                · subst hk; simp [sumStk, initList, Function.update]
                · have hne : (Sum.inr k₃ : (Stk5 ⊕ tmT.K) ⊕ tmF.K) ≠ Sum.inr tmF.k₀ := by
                    simp [hk]
                  simp [S₁, S₀, emptyF, sumStk, Function.update, hne, initList_stk_ne tmF uF hk]
            rw [hstk2] at hp2
            have outRun := hf.toTM2.outputsFun a
            let wF := w.map outF.invFun
            have hp3 := evalsTo_embedStmtR tmF prog (fun l => Sum.inr (Sum.inr l)) (Sum.inl .f2)
              (fun _ => rfl) outRun.steps (initList tmF uF) (haltList tmF wF)
              (none, tmT.initialState) (sumStk emptyLoc emptyT) rfl outRun.evals_in_steps
            have hp4 := revTransfer_evals prog (Sum.inr tmF.k₁) (Sum.inl (Sum.inl .s1))
              (by simp) outF.toFun (.sym .sep) (fun st => st.1.1) (fun st o => ((o, st.1.2), st.2))
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl)
              (Sum.inl .f2) (Sum.inl .f3) rfl wF vInit
              (sumStk (sumStk emptyLoc emptyT) (haltList tmF wF).stk) rfl (by simp [sumStk])
            have hwF_map : wF.map outF.toFun = w := by simp [wF, List.map_map, Function.comp_def]
            have hs1_3 : (sumStk (sumStk emptyLoc emptyT) (haltList tmF wF).stk)
                (Sum.inl (Sum.inl .s1)) = [] := rfl
            rw [hs1_3, List.append_nil, hwF_map, show wF.length = w.length by simp [wF]] at hp4
            let S₄ := Function.update
              (Function.update (sumStk (sumStk emptyLoc emptyT) (haltList tmF wF).stk)
                (Sum.inr tmF.k₁) [])
              (Sum.inl (Sum.inl .s1)) w.reverse
            have hp5 := revTransfer_evals prog (Sum.inl (Sum.inl .s1)) (Sum.inl (Sum.inl .s4))
              (by simp) id (.sym .sep) (fun st => st.1.1) (fun st o => ((o, st.1.2), st.2))
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl)
              (Sum.inl .f3) (Sum.inl .done) rfl w.reverse vInit S₄ rfl (Function.update_self ..)
            have hs4_4 : S₄ (Sum.inl (Sum.inl .s4)) = [] := by
              dsimp [S₄]
              rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
            rw [hs4_4, List.append_nil, List.map_id, List.reverse_reverse,
              List.length_reverse] at hp5
            have hstk5 : Function.update (Function.update S₄ (Sum.inl (Sum.inl .s1)) [])
                (Sum.inl (Sum.inl .s4)) w = (haltList tm out0).stk := by
              funext k
              rcases k with (k₁ | k₂) | k₃
              · cases k₁ <;>
                  simp [S₄, emptyLoc, tm, branchPairFinTM2, haltList, Function.update, hout0]
              · simp [S₄, emptyT, tm, branchPairFinTM2, haltList, Function.update]
              · by_cases hk : k₃ = tmF.k₁
                · subst hk; simp [S₄, tm, branchPairFinTM2, haltList, Function.update]
                · simp [S₄, tm, branchPairFinTM2, haltList, Function.update, hk]
            rw [hstk5] at hp5
            let ev0 : EvalsTo tm.step (initList tm in0) (some ⟨some (Sum.inl .f0), vInit, S₀⟩) :=
              ⟨1, hp0⟩
            let ev1 : EvalsTo tm.step ⟨some (Sum.inl .f0), vInit, S₀⟩
                (some ⟨some (Sum.inl .f1), vInit, S₁⟩) := ⟨(ea.encode a).length + 1, hp1⟩
            let ev2 : EvalsTo tm.step ⟨some (Sum.inl .f1), vInit, S₁⟩
                (some ⟨some (Sum.inr (Sum.inr tmF.main)), vInit,
                  sumStk (sumStk emptyLoc emptyT) (initList tmF uF).stk⟩) :=
              ⟨(ea.encode a).length + 1, hp2⟩
            let ev3 : EvalsTo tm.step
                ⟨some (Sum.inr (Sum.inr tmF.main)), vInit,
                  sumStk (sumStk emptyLoc emptyT) (initList tmF uF).stk⟩
                (some ⟨some (Sum.inl .f2), vInit,
                  sumStk (sumStk emptyLoc emptyT) (haltList tmF wF).stk⟩) := ⟨outRun.steps, hp3⟩
            let ev4 : EvalsTo tm.step
                ⟨some (Sum.inl .f2), vInit,
                  sumStk (sumStk emptyLoc emptyT) (haltList tmF wF).stk⟩
                (some ⟨some (Sum.inl .f3), vInit, S₄⟩) := ⟨w.length + 1, hp4⟩
            let ev5 : EvalsTo tm.step ⟨some (Sum.inl .f3), vInit, S₄⟩
                (some ⟨some (Sum.inl .done), vInit, (haltList tm out0).stk⟩) := ⟨w.length + 1, hp5⟩
            let ev6 : EvalsTo tm.step ⟨some (Sum.inl .done), vInit, (haltList tm out0).stk⟩
                (some (haltList tm out0)) := ⟨1, rfl⟩
            have hw_le : w.length ≤
                (outLenPoly hf.toTM2).eval ((pairEnc boolEnc ea).encode (false, a)).length :=
              le_trans (tm2ComputableInPolyTime_output_length_le hf.toTM2 a)
                (poly_eval_mono (outLenPoly hf.toTM2) hu_le)
            have hs_le : outRun.steps ≤
                hf.toTM2.time.eval ((pairEnc boolEnc ea).encode (false, a)).length :=
              le_trans outRun.steps_le_m (poly_eval_mono hf.toTM2.time hu_le)
            refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
              (evalsTo_seq ev0 ev1) ev2) ev3) ev4) ev5) ev6, ?_⟩
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
            dsimp only [evalsTo_seq, EvalsTo.trans, ev0, ev1, ev2, ev3, ev4, ev5, ev6]
            omega
        | true =>
            dsimp only [u] at hu_le ⊢
            let w := eb.encode (fT a)
            let out0 := List.map (Equiv.refl TreeSym).invFun w
            have hin0 : in0 = .lbr :: .sym .tick :: .rbr :: ea.encode a := List.map_id _
            have hout0 : out0 = w := List.map_id _
            let S₀ := sumStk (sumStk (Function.update emptyLoc .s0 (ea.encode a)) emptyT) emptyF
            have hp0 : (flip bind (Turing.TM2.step prog))^[1] (some (initList tm in0)) =
                some ⟨some (Sum.inl .t0), vInit, S₀⟩ := by
              rw [hinit_cfg]
              change Turing.TM2.step prog ⟨some (Sum.inl .dispatch), vInit, S_init⟩ = _
              have hs0 : S_init (Sum.inl (Sum.inl .s0)) =
                  .lbr :: .sym .tick :: .rbr :: ea.encode a := by
                simp [S_init, sumStk, hin0]
              simp only [Turing.TM2.step, prog, branchPairProg, Turing.TM2.stepAux, hs0,
                List.tail_cons]
              have htail1 : Function.update S_init (Sum.inl (Sum.inl .s0))
                  (.sym .tick :: .rbr :: ea.encode a) (Sum.inl (Sum.inl .s0)) =
                  .sym .tick :: .rbr :: ea.encode a := Function.update_self ..
              rw [htail1]
              simp only [List.head?_cons, List.tail_cons, Option.some.injEq, reduceCtorEq,
                decide_false, cond]
              have htail2 : Function.update
                  (Function.update S_init (Sum.inl (Sum.inl .s0))
                    (.sym .tick :: .rbr :: ea.encode a))
                  (Sum.inl (Sum.inl .s0)) (.rbr :: ea.encode a) (Sum.inl (Sum.inl .s0)) =
                  .rbr :: ea.encode a := Function.update_self ..
              rw [htail2]
              simp only [List.tail_cons]
              congr 2; funext k
              rcases k with (k₁ | k₂) | k₃
              · cases k₁ <;> simp [S_init, S₀, emptyLoc, sumStk, Function.update]
              · simp [S_init, S₀, emptyT, sumStk, Function.update]
              · simp [S_init, S₀, emptyF, Function.update]
            have hp1 := revTransfer_evals prog (Sum.inl (Sum.inl .s0)) (Sum.inl (Sum.inl .s1))
              (by simp) id (.sym .sep) (fun st => st.1.1) (fun st o => ((o, st.1.2), st.2))
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl)
              (Sum.inl .t0) (Sum.inl .t1) rfl (ea.encode a) vInit S₀ rfl (by simp [S₀, sumStk])
            have hs1_0 : S₀ (Sum.inl (Sum.inl .s1)) = [] := rfl
            rw [hs1_0, List.append_nil, List.map_id] at hp1
            let S₁ := Function.update (Function.update S₀ (Sum.inl (Sum.inl .s0)) [])
              (Sum.inl (Sum.inl .s1)) (ea.encode a).reverse
            let uT := (ea.encode a).map inT.invFun
            have hp2 := revTransfer_evals prog (Sum.inl (Sum.inl .s1)) (Sum.inl (Sum.inr tmT.k₀))
              (by simp) inT.invFun (inT.invFun (.sym .sep))
              (fun st => st.1.1.map inT.invFun) (fun st o => ((o.map inT.toFun, st.1.2), st.2))
              (fun _ o => by cases o <;> simp) (fun _ _ _ => rfl)
              (fun ⟨⟨o, _⟩, _⟩ => by cases o <;> simp)
              (Sum.inl .t1) (Sum.inr (Sum.inl tmT.main)) rfl
              (ea.encode a).reverse vInit S₁ rfl (Function.update_self ..)
            have hT0_1 : S₁ (Sum.inl (Sum.inr tmT.k₀)) = [] := by
              dsimp [S₁, S₀]
              rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
            have huT_rev : ((ea.encode a).reverse.map inT.invFun).reverse = uT := by
              rw [← List.map_reverse, List.reverse_reverse]
            rw [hT0_1, List.append_nil, List.length_reverse, huT_rev] at hp2
            have hstk2 : Function.update (Function.update S₁ (Sum.inl (Sum.inl .s1)) [])
                (Sum.inl (Sum.inr tmT.k₀)) uT =
                sumStk (sumStk emptyLoc (initList tmT uT).stk) emptyF := by
              funext k
              rcases k with (k₁ | k₂) | k₃
              · cases k₁ <;> simp [S₁, S₀, emptyLoc, sumStk, Function.update]
              · by_cases hk : k₂ = tmT.k₀
                · subst hk; simp [sumStk, initList, Function.update]
                · have hne : (Sum.inl (Sum.inr k₂) : (Stk5 ⊕ tmT.K) ⊕ tmF.K) ≠
                      Sum.inl (Sum.inr tmT.k₀) := by simp [hk]
                  simp [S₁, S₀, emptyT, sumStk, Function.update, hne, initList_stk_ne tmT uT hk]
              · simp [S₁, S₀, emptyF, sumStk, Function.update]
            rw [hstk2] at hp2
            have outRun := ht.toTM2.outputsFun a
            let wT := w.map outT.invFun
            have hp3 := evalsTo_embedStmtL_R tmT prog (fun l => Sum.inr (Sum.inl l)) (Sum.inl .t2)
              (fun _ => rfl) outRun.steps (initList tmT uT) (haltList tmT wT)
              none tmF.initialState emptyLoc emptyF rfl outRun.evals_in_steps
            have hp4 := revTransfer_evals prog (Sum.inl (Sum.inr tmT.k₁)) (Sum.inl (Sum.inl .s1))
              (by simp) outT.toFun (.sym .sep) (fun st => st.1.1) (fun st o => ((o, st.1.2), st.2))
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl)
              (Sum.inl .t2) (Sum.inl .t3) rfl wT vInit
              (sumStk (sumStk emptyLoc (haltList tmT wT).stk) emptyF) rfl (by simp [sumStk])
            have hwT_map : wT.map outT.toFun = w := by simp [wT, List.map_map, Function.comp_def]
            have hs1_3 : (sumStk (sumStk emptyLoc (haltList tmT wT).stk) emptyF)
                (Sum.inl (Sum.inl .s1)) = [] := rfl
            rw [hs1_3, List.append_nil, hwT_map, show wT.length = w.length by simp [wT]] at hp4
            let S₄ := Function.update
              (Function.update (sumStk (sumStk emptyLoc (haltList tmT wT).stk) emptyF)
                (Sum.inl (Sum.inr tmT.k₁)) [])
              (Sum.inl (Sum.inl .s1)) w.reverse
            have hp5 := revTransfer_evals prog (Sum.inl (Sum.inl .s1)) (Sum.inl (Sum.inl .s4))
              (by simp) id (.sym .sep) (fun st => st.1.1) (fun st o => ((o, st.1.2), st.2))
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl)
              (Sum.inl .t3) (Sum.inl .done) rfl w.reverse vInit S₄ rfl (Function.update_self ..)
            have hs4_4 : S₄ (Sum.inl (Sum.inl .s4)) = [] := by
              dsimp [S₄]
              rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
            rw [hs4_4, List.append_nil, List.map_id, List.reverse_reverse,
              List.length_reverse] at hp5
            have hstk5 : Function.update (Function.update S₄ (Sum.inl (Sum.inl .s1)) [])
                (Sum.inl (Sum.inl .s4)) w = (haltList tm out0).stk := by
              funext k
              rcases k with (k₁ | k₂) | k₃
              · cases k₁ <;>
                  simp [S₄, emptyLoc, tm, branchPairFinTM2, haltList, Function.update, hout0]
              · by_cases hk : k₂ = tmT.k₁
                · subst hk; simp [S₄, tm, branchPairFinTM2, haltList, Function.update]
                · simp [S₄, tm, branchPairFinTM2, haltList, Function.update, hk]
              · simp [S₄, emptyF, tm, branchPairFinTM2, haltList, Function.update]
            rw [hstk5] at hp5
            let ev0 : EvalsTo tm.step (initList tm in0) (some ⟨some (Sum.inl .t0), vInit, S₀⟩) :=
              ⟨1, hp0⟩
            let ev1 : EvalsTo tm.step ⟨some (Sum.inl .t0), vInit, S₀⟩
                (some ⟨some (Sum.inl .t1), vInit, S₁⟩) := ⟨(ea.encode a).length + 1, hp1⟩
            let ev2 : EvalsTo tm.step ⟨some (Sum.inl .t1), vInit, S₁⟩
                (some ⟨some (Sum.inr (Sum.inl tmT.main)), vInit,
                  sumStk (sumStk emptyLoc (initList tmT uT).stk) emptyF⟩) :=
              ⟨(ea.encode a).length + 1, hp2⟩
            let ev3 : EvalsTo tm.step
                ⟨some (Sum.inr (Sum.inl tmT.main)), vInit,
                  sumStk (sumStk emptyLoc (initList tmT uT).stk) emptyF⟩
                (some ⟨some (Sum.inl .t2), vInit,
                  sumStk (sumStk emptyLoc (haltList tmT wT).stk) emptyF⟩) := ⟨outRun.steps, hp3⟩
            let ev4 : EvalsTo tm.step
                ⟨some (Sum.inl .t2), vInit,
                  sumStk (sumStk emptyLoc (haltList tmT wT).stk) emptyF⟩
                (some ⟨some (Sum.inl .t3), vInit, S₄⟩) := ⟨w.length + 1, hp4⟩
            let ev5 : EvalsTo tm.step ⟨some (Sum.inl .t3), vInit, S₄⟩
                (some ⟨some (Sum.inl .done), vInit, (haltList tm out0).stk⟩) := ⟨w.length + 1, hp5⟩
            let ev6 : EvalsTo tm.step ⟨some (Sum.inl .done), vInit, (haltList tm out0).stk⟩
                (some (haltList tm out0)) := ⟨1, rfl⟩
            have hw_le : w.length ≤
                (outLenPoly ht.toTM2).eval ((pairEnc boolEnc ea).encode (true, a)).length :=
              le_trans (tm2ComputableInPolyTime_output_length_le ht.toTM2 a)
                (poly_eval_mono (outLenPoly ht.toTM2) hu_le)
            have hs_le : outRun.steps ≤
                ht.toTM2.time.eval ((pairEnc boolEnc ea).encode (true, a)).length :=
              le_trans outRun.steps_le_m (poly_eval_mono ht.toTM2.time hu_le)
            refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
              (evalsTo_seq ev0 ev1) ev2) ev3) ev4) ev5) ev6, ?_⟩
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
            dsimp only [evalsTo_seq, EvalsTo.trans, ev0, ev1, ev2, ev3, ev4, ev5, ev6]
            omega }

noncomputable def PolyComp.ite {α β : Type} {ea : TreeEnc α} {eb : TreeEnc β}
    {c : α → Bool} {fT fF : α → β}
    (hc : PolyComp ea boolEnc c) (ht : PolyComp ea eb fT) (hf : PolyComp ea eb fF) :
    PolyComp ea eb (fun a => if c a then fT a else fF a) :=
  PolyComp.congr (fun _ => rfl)
    ((PolyComp.pair hc (PolyComp.idComp ea)).seq (PolyComp.branchPair ht hf))

/-! ### Bounded Polynomial Iteration (`PolyComp.forLoop`) and Range Flat-Map (`flatMapRange`) -/

def iterFrom {α : Type} (step : ℕ × α → α) (s₀ : α) : ℕ → α
  | 0 => s₀
  | i + 1 => step (i, iterFrom step s₀ i)

def forLoopAux {α : Type} (step : ℕ × α → α) : ℕ → ℕ → α → α
  | 0, _, s => s
  | rem + 1, idx, s => forLoopAux step rem (idx + 1) (step (idx, s))

def forLoop {α : Type} (step : ℕ × α → α) (p : ℕ × α) : α :=
  forLoopAux step p.1 0 p.2

lemma forLoopAux_iterFrom {α : Type} (step : ℕ × α → α) (s₀ : α) :
    ∀ (rem idx : ℕ), forLoopAux step rem idx (iterFrom step s₀ idx) =
      iterFrom step s₀ (idx + rem)
  | 0, idx => by simp [forLoopAux]
  | rem + 1, idx => by
      dsimp [forLoopAux]
      have h1 : step (idx, iterFrom step s₀ idx) = iterFrom step s₀ (idx + 1) := rfl
      rw [h1, forLoopAux_iterFrom step s₀ rem (idx + 1)]
      congr 1; omega

lemma forLoop_eq_iterFrom {α : Type} (step : ℕ × α → α) (n : ℕ) (s₀ : α) :
    forLoop step (n, s₀) = iterFrom step s₀ n := by
  simpa [forLoop, iterFrom] using forLoopAux_iterFrom step s₀ n 0

inductive LoopLbl : Type
  | check | pushState | pushRbr | copyIdx | pushLbr | restoreIdx | pullOut
  | exitClearIdx | exitOut | done
  deriving DecidableEq

instance : Fintype LoopLbl where
  elems := {.check, .pushState, .pushRbr, .copyIdx, .pushLbr, .restoreIdx, .pullOut,
    .exitClearIdx, .exitOut, .done}
  complete x := by cases x <;> simp

def forLoopProg (tmS : FinTM2) (inS : tmS.Γ tmS.k₀ ≃ TreeSym) (outS : tmS.Γ tmS.k₁ ≃ TreeSym) :
    (Lbl8 ⊕ tmS.Λ ⊕ LoopLbl) →
      Turing.TM2.Stmt (sumΓ treeStk5Γ tmS.Γ) (Lbl8 ⊕ tmS.Λ ⊕ LoopLbl) (Option TreeSym × tmS.σ)
  | Sum.inl l =>
      embedStmtL (Γ₂ := tmS.Γ) (σ₂ := tmS.σ) Sum.inl (Sum.inr (Sum.inr .check)) (mapFstPreProg l)
  | Sum.inr (Sum.inl ls) =>
      embedStmtR (Γ₁ := treeStk5Γ) (σ₁ := Option TreeSym)
        (fun l => Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr .pullOut)) (tmS.m ls)
  | Sum.inr (Sum.inr .check) =>
      .pop (Sum.inl .s1) (fun v x => (x, v.2))
        (.branch (fun v => v.1.isSome)
          (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inr (Sum.inr .pushState)))
          (.load (fun v => (none, v.2)) (.goto fun _ => Sum.inr (Sum.inr .exitClearIdx))))
  | Sum.inr (Sum.inr .pushState) =>
      revTransferStmt (Γ := sumΓ treeStk5Γ tmS.Γ)
        (Sum.inl .s3) (Sum.inr tmS.k₀) inS.invFun (inS.invFun (.sym .sep))
        (fun v => v.1.map inS.invFun) (fun v o => (o.map inS.toFun, v.2))
        (Sum.inr (Sum.inr .pushState)) (Sum.inr (Sum.inr .pushRbr))
  | Sum.inr (Sum.inr .pushRbr) =>
      .push (Sum.inr tmS.k₀) (fun _ => inS.invFun .rbr)
        (.goto fun _ => Sum.inr (Sum.inr .copyIdx))
  | Sum.inr (Sum.inr .copyIdx) =>
      dupRevTransferStmt (Γ := sumΓ treeStk5Γ tmS.Γ)
        (Sum.inl .s2) (Sum.inl .s0) (Sum.inr tmS.k₀)
        id (.sym .sep) inS.invFun (inS.invFun (.sym .sep))
        (fun v => v.1) (fun v o => (o, v.2))
        (Sum.inr (Sum.inr .copyIdx)) (Sum.inr (Sum.inr .pushLbr))
  | Sum.inr (Sum.inr .pushLbr) =>
      .push (Sum.inr tmS.k₀) (fun _ => inS.invFun .lbr)
        (.push (Sum.inl .s2) (fun _ => .sym .tick)
          (.goto fun _ => Sum.inr (Sum.inr .restoreIdx)))
  | Sum.inr (Sum.inr .restoreIdx) =>
      revTransferStmt (Γ := sumΓ treeStk5Γ tmS.Γ)
        (Sum.inl .s0) (Sum.inl .s2) id (.sym .sep)
        (fun v => v.1) (fun v o => (o, v.2))
        (Sum.inr (Sum.inr .restoreIdx)) (Sum.inr (Sum.inl tmS.main))
  | Sum.inr (Sum.inr .pullOut) =>
      revTransferStmt (Γ := sumΓ treeStk5Γ tmS.Γ)
        (Sum.inr tmS.k₁) (Sum.inl .s3) outS.toFun (.sym .sep)
        (fun v => v.1) (fun v o => (o, v.2))
        (Sum.inr (Sum.inr .pullOut)) (Sum.inr (Sum.inr .check))
  | Sum.inr (Sum.inr .exitClearIdx) =>
      clearStkStmt (Γ := sumΓ treeStk5Γ tmS.Γ) (Sum.inl .s2)
        (fun v => v.1) (fun v o => (o, v.2))
        (Sum.inr (Sum.inr .exitClearIdx)) (Sum.inr (Sum.inr .exitOut))
  | Sum.inr (Sum.inr .exitOut) =>
      revTransferStmt (Γ := sumΓ treeStk5Γ tmS.Γ)
        (Sum.inl .s3) (Sum.inl .s4) id (.sym .sep)
        (fun v => v.1) (fun v o => (o, v.2))
        (Sum.inr (Sum.inr .exitOut)) (Sum.inr (Sum.inr .done))
  | Sum.inr (Sum.inr .done) => .halt

abbrev forLoopFinTM2 (tmS : FinTM2) (inS : tmS.Γ tmS.k₀ ≃ TreeSym)
    (outS : tmS.Γ tmS.k₁ ≃ TreeSym) : FinTM2 :=
  letI : DecidableEq tmS.K := tmS.kDecidableEq
  letI : Fintype tmS.K := tmS.kFin
  letI : Fintype tmS.Λ := tmS.ΛFin
  letI : Fintype tmS.σ := tmS.σFin
  let Γ_all : (Stk5 ⊕ tmS.K) → Type := sumΓ treeStk5Γ tmS.Γ
  letI : Fintype (Γ_all (Sum.inl .s0)) := inferInstance
  { K := Stk5 ⊕ tmS.K
    k₀ := Sum.inl .s0
    k₁ := Sum.inl .s4
    Γ := Γ_all
    Λ := Lbl8 ⊕ tmS.Λ ⊕ LoopLbl
    main := Sum.inl .l0
    σ := Option TreeSym × tmS.σ
    initialState := (none, tmS.initialState)
    m := forLoopProg tmS inS outS }

noncomputable def PolyComp.forLoop {α : Type} {ea : TreeEnc α} {step : ℕ × α → α}
    (hstep : PolyComp (pairEnc natEnc ea) ea step)
    (pState : Polynomial ℕ)
    (hBound : ∀ (n : ℕ) (s₀ : α) (i : ℕ), i ≤ n →
      (ea.encode (iterFrom step s₀ i)).length ≤
        pState.eval (((pairEnc natEnc ea).encode (n, s₀)).length)) :
    PolyComp (pairEnc natEnc ea) ea (_root_.TruthMines.PerfectCompletenessQPCP.forLoop step) where
  stkAlphabetFin := sumΓFintype (fun _ => inferInstance) hstep.stkAlphabetFin
  toTM2 :=
    let pIter : Polynomial ℕ :=
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * pState +
        hstep.toTM2.time.comp (Polynomial.X + Polynomial.C 2 + pState) + Polynomial.C 8
    { tm := forLoopFinTM2 hstep.toTM2.tm hstep.toTM2.inputAlphabet hstep.toTM2.outputAlphabet
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.X * pIter + Polynomial.C 2 * Polynomial.X + pState + Polynomial.C 10
      outputsFun := fun ⟨n, s₀⟩ => by
        let tmS := hstep.toTM2.tm
        let inS := hstep.toTM2.inputAlphabet
        let outS := hstep.toTM2.outputAlphabet
        let _ : DecidableEq tmS.K := tmS.kDecidableEq
        let tm := forLoopFinTM2 tmS inS outS
        let prog := forLoopProg tmS inS outS
        let L_in := ((pairEnc natEnc ea).encode (n, s₀)).length
        have hL_eq : L_in = n + 2 + (ea.encode s₀).length := by
          dsimp [L_in, pairEnc, natEnc]; simp; omega
        let in0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc natEnc ea).encode (n, s₀))
        have hin0 : in0 = (.lbr :: List.replicate n (.sym .tick) ++ [.rbr]) ++ ea.encode s₀ :=
          List.map_id _
        let emptyR : ∀ k : tmS.K, List (tmS.Γ k) := fun _ => []
        let loopLoc (rem idx : ℕ) (s : α) : Stk5 → List TreeSym
          | .s0 => []
          | .s1 => List.replicate rem (.sym .tick)
          | .s2 => List.replicate idx (.sym .tick)
          | .s3 => (ea.encode s).reverse
          | .s4 => []
        let S_loc0 : Stk5 → List TreeSym := Function.update (fun _ => []) .s0 in0
        have hinit_stk : (initList tm in0).stk = sumStk S_loc0 emptyR := by
          funext k
          rcases k with k₁ | k₂
          · cases k₁ <;> simp [tm, forLoopFinTM2, initList, sumStk, S_loc0]
          · simp [tm, forLoopFinTM2, initList, sumStk, emptyR]
        -- Init phase via `mapFstPreProg` + `iterate_embedStmtL`:
        have hloc1 := splitPair_evals mapFstPreProg .s0 .s1 .s2 (by decide) (by decide)
          (by decide) .l0 .l1 .l2 rfl rfl (natEnc.balanced n) (ea.encode s₀) S_loc0
          (by dsimp [S_loc0, natEnc] at hin0 ⊢; rw [Function.update_self, hin0]) rfl
        have hloc1_s1 : S_loc0 .s1 = [] := rfl
        rw [hloc1_s1, List.append_nil] at hloc1
        let S_loc1 := Function.update (Function.update S_loc0 .s0 (ea.encode s₀)) .s1
          (natEnc.encode n).reverse
        have hloc2 := revTransfer_evals mapFstPreProg .s0 .s3 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
          (ea.encode s₀) none S_loc1 rfl
          (by dsimp [S_loc1]; rw [Function.update_of_ne (by decide), Function.update_self])
        have hloc1_s3 : S_loc1 .s3 = [] := rfl
        rw [hloc1_s3, List.append_nil, List.map_id] at hloc2
        have hloc2_eq : Function.update (Function.update S_loc1 .s0 []) .s3 (ea.encode s₀).reverse =
            loopLoc n 0 s₀ := by
          funext k
          cases k <;> simp [S_loc1, S_loc0, loopLoc, natEnc, Function.update]
        rw [hloc2_eq] at hloc2
        have hloc_tot := iterate_step_trans _ hloc1 hloc2
        have hpInit0 := iterate_embedStmtL mapFstPreProg prog Sum.inl
          (Sum.inr (Sum.inr .check)) (fun _ => rfl)
          (((natEnc.encode n).length + 2) + ((ea.encode s₀).length + 1))
          .l0 .l3 none none S_loc0 (loopLoc n 0 s₀) tmS.initialState emptyR hloc_tot
        have hpInit_pre := (congrArg
          (fun S => (flip bind (Turing.TM2.step prog))^[
              ((natEnc.encode n).length + 2) + ((ea.encode s₀).length + 1)]
            (some ⟨some (Sum.inl .l0), (none, tmS.initialState), S⟩))
          hinit_stk).trans hpInit0
        let evInit0 : EvalsTo tm.step (initList tm in0)
            (some ⟨some (Sum.inl .l3), (none, tmS.initialState),
              sumStk (loopLoc n 0 s₀) emptyR⟩) :=
          ⟨((natEnc.encode n).length + 2) + ((ea.encode s₀).length + 1), hpInit_pre⟩
        let evInit1 : EvalsTo tm.step
            ⟨some (Sum.inl .l3), (none, tmS.initialState), sumStk (loopLoc n 0 s₀) emptyR⟩
            (some ⟨some (Sum.inr (Sum.inr .check)), (none, tmS.initialState),
              sumStk (loopLoc n 0 s₀) emptyR⟩) := ⟨1, rfl⟩
        -- Inductive simulation across `rem` remaining iterations (`idx + rem = n`):
        let B_iter := pIter.eval L_in
        let sFin := _root_.TruthMines.PerfectCompletenessQPCP.forLoop step (n, s₀)
        have hsFin_eq : iterFrom step s₀ n = sFin := (forLoop_eq_iterFrom step n s₀).symm
        let out0 := List.map (Equiv.refl TreeSym).invFun (ea.encode sFin)
        have hout0 : out0 = ea.encode sFin := List.map_id _
        let hloop : ∀ (rem idx : ℕ), idx + rem = n →
            Σ' ev : EvalsTo tm.step
              ⟨some (Sum.inr (Sum.inr .check)), (none, tmS.initialState),
                sumStk (loopLoc rem idx (iterFrom step s₀ idx)) emptyR⟩
              (some (haltList tm out0)),
              ev.steps ≤ rem * B_iter + (L_in + pState.eval L_in + 4) := by
          intro rem
          induction rem with
          | zero =>
              intro idx hidx
              have hidx_eq : idx = n := by omega
              subst idx
              rw [hsFin_eq]
              have hchk0 : (flip bind (Turing.TM2.step prog))^[1]
                  (some ⟨some (Sum.inr (Sum.inr .check)), (none, tmS.initialState),
                    sumStk (loopLoc 0 n sFin) emptyR⟩) =
                  some ⟨some (Sum.inr (Sum.inr .exitClearIdx)), (none, tmS.initialState),
                    sumStk (loopLoc 0 n sFin) emptyR⟩ := by
                change Turing.TM2.step prog
                  ⟨some (Sum.inr (Sum.inr .check)), (none, tmS.initialState),
                    sumStk (loopLoc 0 n sFin) emptyR⟩ = _
                simp only [Turing.TM2.step, prog, forLoopProg, Turing.TM2.stepAux]
                have hs1 : sumStk (loopLoc 0 n sFin) emptyR (Sum.inl .s1) = [] := rfl
                rw [hs1]
                simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond]
                congr 2; funext k
                rcases k with k₁ | k₂
                · cases k₁ <;> simp [loopLoc, sumStk, Function.update]
                · simp [emptyR, sumStk, Function.update]
              have hex1 := clearStk_evals prog (Sum.inl .s2)
                (fun st => st.1) (fun st o => (o, st.2))
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _⟩ => rfl)
                (Sum.inr (Sum.inr .exitClearIdx)) (Sum.inr (Sum.inr .exitOut)) rfl
                (List.replicate n (.sym .tick)) (none, tmS.initialState)
                (sumStk (loopLoc 0 n sFin) emptyR) rfl rfl
              rw [List.length_replicate] at hex1
              let S_ex1 := Function.update (sumStk (loopLoc 0 n sFin) emptyR) (Sum.inl .s2) []
              have hex2 := revTransfer_evals prog (Sum.inl .s3) (Sum.inl .s4) (by simp)
                id (.sym .sep) (fun st => st.1) (fun st o => (o, st.2))
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _⟩ => rfl)
                (Sum.inr (Sum.inr .exitOut)) (Sum.inr (Sum.inr .done)) rfl
                (ea.encode sFin).reverse (none, tmS.initialState) S_ex1 rfl
                (by dsimp [S_ex1]; rw [Function.update_of_ne (by simp)]; rfl)
              have hs4_ex1 : S_ex1 (Sum.inl .s4) = [] := by
                dsimp [S_ex1]; rw [Function.update_of_ne (by simp)]; rfl
              rw [hs4_ex1, List.append_nil, List.map_id, List.reverse_reverse,
                List.length_reverse] at hex2
              have hstk_fin : Function.update (Function.update S_ex1 (Sum.inl .s3) [])
                  (Sum.inl .s4) (ea.encode sFin) = (haltList tm out0).stk := by
                funext k
                rcases k with k₁ | k₂
                · cases k₁ <;>
                    simp [S_ex1, loopLoc, tm, forLoopFinTM2, haltList, Function.update, hout0]
                · simp [S_ex1, emptyR, tm, forLoopFinTM2, haltList, Function.update]
              rw [hstk_fin] at hex2
              let ev0 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inr .check)), (none, tmS.initialState),
                    sumStk (loopLoc 0 n sFin) emptyR⟩
                  (some ⟨some (Sum.inr (Sum.inr .exitClearIdx)), (none, tmS.initialState),
                    sumStk (loopLoc 0 n sFin) emptyR⟩) := ⟨1, hchk0⟩
              let ev1 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inr .exitClearIdx)), (none, tmS.initialState),
                    sumStk (loopLoc 0 n sFin) emptyR⟩
                  (some ⟨some (Sum.inr (Sum.inr .exitOut)), (none, tmS.initialState), S_ex1⟩) :=
                ⟨n + 1, hex1⟩
              let ev2 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inr .exitOut)), (none, tmS.initialState), S_ex1⟩
                  (some ⟨some (Sum.inr (Sum.inr .done)), (none, tmS.initialState),
                    (haltList tm out0).stk⟩) := ⟨(ea.encode sFin).length + 1, hex2⟩
              let ev3 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inr .done)), (none, tmS.initialState),
                    (haltList tm out0).stk⟩
                  (some (haltList tm out0)) := ⟨1, rfl⟩
              have hfin_len : (ea.encode sFin).length ≤ pState.eval L_in := by
                rw [← hsFin_eq]; exact hBound n s₀ n (le_refl n)
              refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq ev0 ev1) ev2) ev3, ?_⟩
              dsimp only [evalsTo_seq, EvalsTo.trans, ev0, ev1, ev2, ev3]
              omega
          | succ rem' ih =>
              intro idx hidx
              let sCur := iterFrom step s₀ idx
              let sNxt := iterFrom step s₀ (idx + 1)
              have hsNxt_eq : step (idx, sCur) = sNxt := rfl
              -- 1. `.check` pops 1 tick from `.s1` (`rem' + 1 -> rem'`):
              have hchk : (flip bind (Turing.TM2.step prog))^[1]
                  (some ⟨some (Sum.inr (Sum.inr .check)), (none, tmS.initialState),
                    sumStk (loopLoc (rem' + 1) idx sCur) emptyR⟩) =
                  some ⟨some (Sum.inr (Sum.inr .pushState)), (none, tmS.initialState),
                    sumStk (loopLoc rem' idx sCur) emptyR⟩ := by
                change Turing.TM2.step prog
                  ⟨some (Sum.inr (Sum.inr .check)), (none, tmS.initialState),
                    sumStk (loopLoc (rem' + 1) idx sCur) emptyR⟩ = _
                simp only [Turing.TM2.step, prog, forLoopProg, Turing.TM2.stepAux]
                have hs1 : sumStk (loopLoc (rem' + 1) idx sCur) emptyR (Sum.inl .s1) =
                    .sym .tick :: List.replicate rem' (.sym .tick) := by
                  simp [sumStk, loopLoc, List.replicate_succ]
                rw [hs1]
                simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond]
                congr 2; funext k
                rcases k with k₁ | k₂
                · cases k₁ <;> simp [loopLoc, sumStk, Function.update]
                · simp [emptyR, sumStk, Function.update]
              -- 2. `.pushState`: transfer `.s3` (`(ea.encode sCur).reverse`) -> `tmS.k₀`:
              have hps := revTransfer_evals prog (Sum.inl .s3) (Sum.inr tmS.k₀) (by simp)
                inS.invFun (inS.invFun (.sym .sep))
                (fun st => st.1.map inS.invFun) (fun st o => (o.map inS.toFun, st.2))
                (fun _ o => by cases o <;> simp) (fun _ _ _ => rfl)
                (fun ⟨o, _⟩ => by cases o <;> simp)
                (Sum.inr (Sum.inr .pushState)) (Sum.inr (Sum.inr .pushRbr)) rfl
                (ea.encode sCur).reverse (none, tmS.initialState)
                (sumStk (loopLoc rem' idx sCur) emptyR) rfl rfl
              have hk0_0 : (sumStk (loopLoc rem' idx sCur) emptyR) (Sum.inr tmS.k₀) = [] := rfl
              have hsCur_rev : ((ea.encode sCur).reverse.map inS.invFun).reverse =
                  (ea.encode sCur).map inS.invFun := by
                rw [← List.map_reverse, List.reverse_reverse]
              rw [hk0_0, List.append_nil, List.length_reverse, hsCur_rev] at hps
              let S_ps := Function.update
                (Function.update (sumStk (loopLoc rem' idx sCur) emptyR) (Sum.inl .s3) [])
                (Sum.inr tmS.k₀) ((ea.encode sCur).map inS.invFun)
              -- 3. `.pushRbr`: push `inS.invFun .rbr` onto `tmS.k₀`:
              have hpr : (flip bind (Turing.TM2.step prog))^[1]
                  (some ⟨some (Sum.inr (Sum.inr .pushRbr)), (none, tmS.initialState), S_ps⟩) =
                  some ⟨some (Sum.inr (Sum.inr .copyIdx)), (none, tmS.initialState),
                    Function.update S_ps (Sum.inr tmS.k₀)
                      (inS.invFun .rbr :: (ea.encode sCur).map inS.invFun)⟩ := by
                change Turing.TM2.step prog
                  ⟨some (Sum.inr (Sum.inr .pushRbr)), (none, tmS.initialState), S_ps⟩ = _
                have hk0_ps : S_ps (Sum.inr tmS.k₀) = (ea.encode sCur).map inS.invFun :=
                  Function.update_self ..
                simp only [Turing.TM2.step, prog, forLoopProg, Turing.TM2.stepAux, hk0_ps]
              let S_pr := Function.update S_ps (Sum.inr tmS.k₀)
                (inS.invFun .rbr :: (ea.encode sCur).map inS.invFun)
              -- 4. `.copyIdx`: dual transfer `.s2` (`idx` ticks) -> `.s0` and `tmS.k₀`:
              have hci := dupRevTransfer_evals prog (Sum.inl .s2) (Sum.inl .s0) (Sum.inr tmS.k₀)
                (by simp) (by simp) (by simp)
                id (.sym .sep) inS.invFun (inS.invFun (.sym .sep))
                (fun st => st.1) (fun st o => (o, st.2))
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _⟩ => rfl)
                (Sum.inr (Sum.inr .copyIdx)) (Sum.inr (Sum.inr .pushLbr)) rfl
                (List.replicate idx (.sym .tick)) (none, tmS.initialState) S_pr rfl
                (by dsimp [S_pr, S_ps]
                    rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
                      Function.update_of_ne (by simp)]; rfl)
              have hs0_pr : S_pr (Sum.inl .s0) = [] := by
                dsimp [S_pr, S_ps]
                rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
                  Function.update_of_ne (by simp)]; rfl
              have hk0_pr : S_pr (Sum.inr tmS.k₀) =
                  inS.invFun .rbr :: (ea.encode sCur).map inS.invFun := Function.update_self ..
              simp only [hs0_pr, hk0_pr, List.append_nil, List.reverse_replicate,
                List.map_replicate, List.length_replicate, id_eq] at hci
              let S_ci := Function.update
                (Function.update (Function.update S_pr (Sum.inl .s2) []) (Sum.inl .s0)
                  (List.replicate idx (.sym .tick)))
                (Sum.inr tmS.k₀)
                (List.replicate idx (inS.invFun (.sym .tick)) ++
                  (inS.invFun .rbr :: (ea.encode sCur).map inS.invFun))
              -- 5. `.pushLbr`: push `inS.invFun .lbr` onto `tmS.k₀` and 1 tick onto `.s2`:
              let inStep := ((pairEnc natEnc ea).encode (idx, sCur)).map inS.invFun
              have hinStep_eq : inS.invFun .lbr ::
                  (List.replicate idx (inS.invFun (.sym .tick)) ++
                    (inS.invFun .rbr :: (ea.encode sCur).map inS.invFun)) = inStep := by
                dsimp [inStep, pairEnc, natEnc]
                simp [List.map_append, List.map_replicate, List.append_assoc]
              have hpl : (flip bind (Turing.TM2.step prog))^[1]
                  (some ⟨some (Sum.inr (Sum.inr .pushLbr)), (none, tmS.initialState), S_ci⟩) =
                  some ⟨some (Sum.inr (Sum.inr .restoreIdx)), (none, tmS.initialState),
                    Function.update (Function.update S_ci (Sum.inr tmS.k₀) inStep)
                      (Sum.inl .s2) [.sym .tick]⟩ := by
                change Turing.TM2.step prog
                  ⟨some (Sum.inr (Sum.inr .pushLbr)), (none, tmS.initialState), S_ci⟩ = _
                have hk0_ci : S_ci (Sum.inr tmS.k₀) =
                    List.replicate idx (inS.invFun (.sym .tick)) ++
                      (inS.invFun .rbr :: (ea.encode sCur).map inS.invFun) :=
                  Function.update_self ..
                have hs2_ci : Function.update S_ci (Sum.inr tmS.k₀) inStep (Sum.inl .s2) = [] := by
                  dsimp [S_ci]
                  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
                    Function.update_of_ne (by simp), Function.update_self]
                simp only [Turing.TM2.step, prog, forLoopProg, Turing.TM2.stepAux, hk0_ci,
                  hinStep_eq, hs2_ci]
              let S_pl := Function.update (Function.update S_ci (Sum.inr tmS.k₀) inStep)
                (Sum.inl .s2) [.sym .tick]
              -- 6. `.restoreIdx`: transfer `.s0` (`idx` ticks) onto `.s2` (`1` tick -> `idx + 1`):
              have hri := revTransfer_evals prog (Sum.inl .s0) (Sum.inl .s2) (by simp)
                id (.sym .sep) (fun st => st.1) (fun st o => (o, st.2))
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _⟩ => rfl)
                (Sum.inr (Sum.inr .restoreIdx)) (Sum.inr (Sum.inl tmS.main)) rfl
                (List.replicate idx (.sym .tick)) (none, tmS.initialState) S_pl rfl
                (by dsimp [S_pl, S_ci]
                    rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
                      Function.update_of_ne (by simp), Function.update_self])
              have hs2_pl : S_pl (Sum.inl .s2) = List.replicate 1 (.sym .tick) :=
                Function.update_self ..
              rw [hs2_pl, List.map_id, List.reverse_replicate, ← List.replicate_add,
                List.length_replicate] at hri
              let midLoc : Stk5 → List TreeSym
                | .s1 => List.replicate rem' (.sym .tick)
                | .s2 => List.replicate (idx + 1) (.sym .tick)
                | _ => []
              have hstk_ri : Function.update (Function.update S_pl (Sum.inl .s0) [])
                  (Sum.inl .s2) (List.replicate (idx + 1) (.sym .tick)) =
                  sumStk midLoc (initList tmS inStep).stk := by
                funext k
                rcases k with k₁ | k₂
                · cases k₁ <;>
                    simp [S_pl, S_ci, S_pr, S_ps, loopLoc, midLoc, sumStk, Function.update]
                · by_cases hk : k₂ = tmS.k₀
                  · subst hk
                    simp [S_pl, sumStk, initList, Function.update]
                  · simp [S_pl, S_ci, S_pr, S_ps, emptyR, sumStk, initList, Function.update, hk]
              rw [hstk_ri] at hri
              -- 7. Run `tmS` on `(idx, sCur)` via `evalsTo_embedStmtR`:
              have outStep := hstep.toTM2.outputsFun (idx, sCur)
              let outStepS := (ea.encode sNxt).map outS.invFun
              have hrunS := evalsTo_embedStmtR tmS prog (fun l => Sum.inr (Sum.inl l))
                (Sum.inr (Sum.inr .pullOut)) (fun _ => rfl) outStep.steps
                (initList tmS inStep) (haltList tmS outStepS) none midLoc rfl
                outStep.evals_in_steps
              -- 8. `.pullOut`: transfer `tmS.k₁` -> `.s3` (`(ea.encode sNxt).reverse`):
              have hpo := revTransfer_evals prog (Sum.inr tmS.k₁) (Sum.inl .s3) (by simp)
                outS.toFun (.sym .sep) (fun st => st.1) (fun st o => (o, st.2))
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _⟩ => rfl)
                (Sum.inr (Sum.inr .pullOut)) (Sum.inr (Sum.inr .check)) rfl
                outStepS (none, tmS.initialState)
                (sumStk midLoc (haltList tmS outStepS).stk) rfl (by simp [sumStk])
              have houtS_map : outStepS.map outS.toFun = ea.encode sNxt := by
                simp [outStepS, List.map_map, Function.comp_def]
              have hs3_mid : (sumStk midLoc (haltList tmS outStepS).stk) (Sum.inl .s3) = [] := rfl
              rw [hs3_mid, List.append_nil, houtS_map,
                show outStepS.length = (ea.encode sNxt).length by simp [outStepS]] at hpo
              have hstk_po : Function.update
                  (Function.update (sumStk midLoc (haltList tmS outStepS).stk)
                    (Sum.inr tmS.k₁) [])
                  (Sum.inl .s3) (ea.encode sNxt).reverse =
                  sumStk (loopLoc rem' (idx + 1) sNxt) emptyR := by
                funext k
                rcases k with k₁ | k₂
                · cases k₁ <;> simp [midLoc, loopLoc, sumStk, Function.update]
                · by_cases hk : k₂ = tmS.k₁
                  · subst hk; simp [emptyR, sumStk, Function.update]
                  · have hne : (Sum.inr k₂ : Stk5 ⊕ tmS.K) ≠ Sum.inr tmS.k₁ := by simp [hk]
                    simp [emptyR, sumStk, Function.update, hne, haltList_stk_ne tmS outStepS hk]
              rw [hstk_po] at hpo
              -- Combine this iteration with IH on `rem'`:
              obtain ⟨evRest, hRest_le⟩ := ih (idx + 1) (by omega)
              let ev1 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inr .check)), (none, tmS.initialState),
                    sumStk (loopLoc (rem' + 1) idx sCur) emptyR⟩
                  (some ⟨some (Sum.inr (Sum.inr .pushState)), (none, tmS.initialState),
                    sumStk (loopLoc rem' idx sCur) emptyR⟩) := ⟨1, hchk⟩
              let ev2 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inr .pushState)), (none, tmS.initialState),
                    sumStk (loopLoc rem' idx sCur) emptyR⟩
                  (some ⟨some (Sum.inr (Sum.inr .pushRbr)), (none, tmS.initialState), S_ps⟩) :=
                ⟨(ea.encode sCur).length + 1, hps⟩
              let ev3 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inr .pushRbr)), (none, tmS.initialState), S_ps⟩
                  (some ⟨some (Sum.inr (Sum.inr .copyIdx)), (none, tmS.initialState), S_pr⟩) :=
                ⟨1, hpr⟩
              let ev4 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inr .copyIdx)), (none, tmS.initialState), S_pr⟩
                  (some ⟨some (Sum.inr (Sum.inr .pushLbr)), (none, tmS.initialState), S_ci⟩) :=
                ⟨idx + 1, hci⟩
              let ev5 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inr .pushLbr)), (none, tmS.initialState), S_ci⟩
                  (some ⟨some (Sum.inr (Sum.inr .restoreIdx)), (none, tmS.initialState), S_pl⟩) :=
                ⟨1, hpl⟩
              let ev6 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inr .restoreIdx)), (none, tmS.initialState), S_pl⟩
                  (some ⟨some (Sum.inr (Sum.inl tmS.main)), (none, tmS.initialState),
                    sumStk midLoc (initList tmS inStep).stk⟩) := ⟨idx + 1, hri⟩
              let ev7 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inl tmS.main)), (none, tmS.initialState),
                    sumStk midLoc (initList tmS inStep).stk⟩
                  (some ⟨some (Sum.inr (Sum.inr .pullOut)), (none, tmS.initialState),
                    sumStk midLoc (haltList tmS outStepS).stk⟩) := ⟨outStep.steps, hrunS⟩
              let ev8 : EvalsTo tm.step
                  ⟨some (Sum.inr (Sum.inr .pullOut)), (none, tmS.initialState),
                    sumStk midLoc (haltList tmS outStepS).stk⟩
                  (some ⟨some (Sum.inr (Sum.inr .check)), (none, tmS.initialState),
                    sumStk (loopLoc rem' (idx + 1) sNxt) emptyR⟩) :=
                ⟨(ea.encode sNxt).length + 1, hpo⟩
              let evIter := evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
                (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5) ev6) ev7) ev8
              have hCur_le : (ea.encode sCur).length ≤ pState.eval L_in :=
                hBound n s₀ idx (by omega)
              have hNxt_le : (ea.encode sNxt).length ≤ pState.eval L_in :=
                hBound n s₀ (idx + 1) (by omega)
              have hidx_le : idx ≤ L_in := by omega
              have hinS_le : ((pairEnc natEnc ea).encode (idx, sCur)).length ≤
                  (Polynomial.X + Polynomial.C 2 + pState).eval L_in := by
                dsimp [pairEnc, natEnc]
                simp only [List.length_append, List.length_cons, List.length_replicate,
                  List.length_nil, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
                omega
              have hstep_le : outStep.steps ≤
                  (hstep.toTM2.time.comp (Polynomial.X + Polynomial.C 2 + pState)).eval L_in := by
                rw [Polynomial.eval_comp]
                exact le_trans outStep.steps_le_m (poly_eval_mono hstep.toTM2.time hinS_le)
              have hIter_le : evIter.steps ≤ B_iter := by
                dsimp only [B_iter, pIter]
                simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                  Polynomial.eval_X]
                dsimp only [evIter, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6,
                  ev7, ev8]
                omega
              refine ⟨evalsTo_seq evIter evRest, ?_⟩
              dsimp only [evalsTo_seq, EvalsTo.trans]
              calc
                evRest.steps + evIter.steps
                    ≤ (rem' * B_iter + (L_in + pState.eval L_in + 4)) + B_iter :=
                      Nat.add_le_add hRest_le hIter_le
                _ = (rem' + 1) * B_iter + (L_in + pState.eval L_in + 4) := by ring
        obtain ⟨evBody, hBody_le⟩ := hloop n 0 (Nat.zero_add n)
        let evTot := evalsTo_seq (evalsTo_seq evInit0 evInit1) evBody
        have hnat_len : (natEnc.encode n).length = n := List.length_replicate ..
        have hn_le : n * B_iter ≤ L_in * B_iter := Nat.mul_le_mul_right B_iter (by omega)
        refine ⟨evTot, ?_⟩
        change evTot.steps ≤ (Polynomial.X * pIter + Polynomial.C 2 * Polynomial.X +
          pState + Polynomial.C 10).eval L_in
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [evTot, evalsTo_seq, EvalsTo.trans, evInit0, evInit1]
        change evBody.steps + (1 + ((natEnc.encode n).length + 2 + ((ea.encode s₀).length + 1))) ≤
          L_in * B_iter + 2 * L_in + pState.eval L_in + 10
        omega }

def rawAppendProg : Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => .pop .s0 (fun _ _ => none) (.goto fun _ => .l1)
  | .l1 => scanBalancedStmt .s0 .s1 .s2 .l1 .l2
  | .l2 => revTransferStmt (Γ := treeStk5Γ) .s0 .s3 id (.sym .sep) id (fun _ o => o) .l2 .l3
  | .l3 => revTransferStmt (Γ := treeStk5Γ) .s3 .s4 id (.sym .sep) id (fun _ o => o) .l3 .l4
  | .l4 => revTransferStmt (Γ := treeStk5Γ) .s1 .s4 id (.sym .sep) id (fun _ o => o) .l4 .l5
  | _ => .halt

abbrev rawAppendFinTM2 : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := rawAppendProg

noncomputable def rawAppend :
    PolyComp (pairEnc rawEnc rawEnc) rawEnc (fun p => p.1 ++ p.2) where
  stkAlphabetFin := fun _ => inferInstance
  toTM2 :=
    { tm := rawAppendFinTM2
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.C 3 * Polynomial.X + Polynomial.C 7
      outputsFun := fun p => by
        let u := rawEnc.encode p.1
        let v := rawEnc.encode p.2
        let in0 := List.map (Equiv.refl TreeSym).invFun ((pairEnc rawEnc rawEnc).encode p)
        let out0 := List.map (Equiv.refl TreeSym).invFun (rawEnc.encode (p.1 ++ p.2))
        have hin0 : in0 = (.lbr :: u ++ [.rbr]) ++ v := List.map_id _
        have hout0 : out0 = u ++ v := by
          dsimp [out0, rawEnc, u, v]; rw [List.map_id, List.map_append]
        have h0_stk : (initList rawAppendFinTM2 in0).stk .s0 = (.lbr :: u ++ [.rbr]) ++ v := by
          have h1 := initList_stk_eq rawAppendFinTM2 in0
          dsimp only [rawAppendFinTM2] at h1; exact h1.trans hin0
        have hp1 := splitPair_evals rawAppendProg .s0 .s1 .s2 (by decide) (by decide) (by decide)
          .l0 .l1 .l2 rfl rfl (rawEnc.balanced p.1) v (initList rawAppendFinTM2 in0).stk h0_stk rfl
        have hs1_0 : (initList rawAppendFinTM2 in0).stk .s1 = [] := rfl
        rw [hs1_0, List.append_nil] at hp1
        let S₁ := Function.update
          (Function.update (initList rawAppendFinTM2 in0).stk .s0 v) .s1 u.reverse
        have hp2 := revTransfer_evals rawAppendProg .s0 .s3 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
          v none S₁ rfl
          (by dsimp [S₁]; rw [Function.update_of_ne (by decide), Function.update_self])
        have hs3_1 : S₁ .s3 = [] := rfl
        rw [hs3_1, List.append_nil, List.map_id] at hp2
        let S₂ := Function.update (Function.update S₁ .s0 []) .s3 v.reverse
        have hp3 := revTransfer_evals rawAppendProg .s3 .s4 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l3 .l4 rfl
          v.reverse none S₂ rfl (Function.update_self ..)
        have hs4_2 : S₂ .s4 = [] := rfl
        rw [hs4_2, List.append_nil, List.map_id, List.reverse_reverse,
          List.length_reverse] at hp3
        let S₃ := Function.update (Function.update S₂ .s3 []) .s4 v
        have hp4 := revTransfer_evals rawAppendProg .s1 .s4 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l4 .l5 rfl
          u.reverse none S₃ rfl
          (by dsimp [S₃, S₂, S₁]
              rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                Function.update_self])
        have hs4_3 : S₃ .s4 = v := Function.update_self ..
        rw [hs4_3, List.map_id, List.reverse_reverse, List.length_reverse] at hp4
        have hstk4 : Function.update (Function.update S₃ .s1 []) .s4 (u ++ v) =
            (haltList rawAppendFinTM2 out0).stk := by
          funext k
          cases k <;>
            simp [S₃, S₂, S₁, rawAppendFinTM2, initList, haltList, Function.update, hout0]
        rw [hstk4] at hp4
        let ev1 : EvalsTo rawAppendFinTM2.step (initList rawAppendFinTM2 in0)
            (some ⟨some .l2, none, S₁⟩) := ⟨u.length + 2, hp1⟩
        let ev2 : EvalsTo rawAppendFinTM2.step ⟨some .l2, none, S₁⟩
            (some ⟨some .l3, none, S₂⟩) := ⟨v.length + 1, hp2⟩
        let ev3 : EvalsTo rawAppendFinTM2.step ⟨some .l3, none, S₂⟩
            (some ⟨some .l4, none, S₃⟩) := ⟨v.length + 1, hp3⟩
        let ev4 : EvalsTo rawAppendFinTM2.step ⟨some .l4, none, S₃⟩
            (some ⟨some .l5, none, (haltList rawAppendFinTM2 out0).stk⟩) := ⟨u.length + 1, hp4⟩
        let ev5 : EvalsTo rawAppendFinTM2.step
            ⟨some .l5, none, (haltList rawAppendFinTM2 out0).stk⟩
            (some (haltList rawAppendFinTM2 out0)) := ⟨1, rfl⟩
        have hlen : ((pairEnc rawEnc rawEnc).encode p).length = u.length + v.length + 2 := by
          dsimp [pairEnc, u, v]; simp; omega
        refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          hlen]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5]
        omega }

/-- Range flat-map combinator computing `(List.range (cnt a)).flatMap fun i => body (a, i)` in
polynomial time with automatic output-length polynomial synthesis. -/
noncomputable def PolyComp.flatMapRange {α : Type} {ea : TreeEnc α}
    {cnt : α → ℕ} {body : α × ℕ → List CircuitSym}
    (hcnt : PolyComp ea natEnc cnt)
    (hbody : PolyComp (pairEnc ea natEnc) rawEnc body) :
    PolyComp ea rawEnc (fun a => (List.range (cnt a)).flatMap fun i => body (a, i)) :=
  let eSt := pairEnc ea rawEnc
  let stepFn : ℕ × (α × List CircuitSym) → α × List CircuitSym :=
    fun p => (p.2.1, p.2.2 ++ body (p.2.1, p.1))
  let pA : PolyComp (pairEnc natEnc eSt) ea (fun p => p.2.1) :=
    (PolyComp.snd natEnc eSt).seq (PolyComp.fst ea rawEnc)
  let pAcc : PolyComp (pairEnc natEnc eSt) rawEnc (fun p => p.2.2) :=
    (PolyComp.snd natEnc eSt).seq (PolyComp.snd ea rawEnc)
  let pIdx : PolyComp (pairEnc natEnc eSt) natEnc Prod.fst :=
    PolyComp.fst natEnc eSt
  let hstepFn : PolyComp (pairEnc natEnc eSt) eSt stepFn :=
    PolyComp.pair pA ((PolyComp.pair pAcc ((PolyComp.pair pA pIdx).seq hbody)).seq rawAppend)
  let pBody := outLenPoly hbody.toTM2
  let pState : Polynomial ℕ :=
    Polynomial.X + Polynomial.X * pBody.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)
  have hIter_eq : ∀ (a₀ : α) (acc₀ : List CircuitSym) (i : ℕ),
      iterFrom stepFn (a₀, acc₀) i =
        (a₀, acc₀ ++ (List.range i).flatMap fun j => body (a₀, j)) := by
    intro a₀ acc₀ i
    induction i with
    | zero => simp [iterFrom]
    | succ k ih =>
        dsimp only [iterFrom, stepFn]
        rw [ih, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc]
  have hBound : ∀ (n : ℕ) (s₀ : α × List CircuitSym) (i : ℕ), i ≤ n →
      (eSt.encode (iterFrom stepFn s₀ i)).length ≤
        pState.eval (((pairEnc natEnc eSt).encode (n, s₀)).length) := by
    intro n ⟨a₀, acc₀⟩ i hi
    rw [hIter_eq a₀ acc₀ i]
    let L_in := ((pairEnc natEnc eSt).encode (n, (a₀, acc₀))).length
    have hL_in : L_in = n + 2 + ((ea.encode a₀).length + 2 + acc₀.length) := by
      dsimp [L_in, pairEnc, natEnc, eSt, rawEnc]; simp; omega
    let B := (pBody.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)).eval L_in
    have hfm_le : ∀ m : ℕ, m ≤ i →
        ((List.range m).flatMap fun j => body (a₀, j)).length ≤ m * B := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append]
          have h1 := ih (Nat.le_of_succ_le hm)
          have hin_k : ((pairEnc ea natEnc).encode (a₀, k)).length ≤ 2 * L_in + 2 := by
            dsimp [pairEnc, natEnc]
            simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
            omega
          have h2 : (body (a₀, k)).length ≤ B := by
            have hraw : (rawEnc.encode (body (a₀, k))).length = (body (a₀, k)).length := by
              simp [rawEnc]
            rw [← hraw]
            dsimp [B]
            rw [Polynomial.eval_comp]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
            exact le_trans (tm2ComputableInPolyTime_output_length_le hbody.toTM2 (a₀, k))
              (poly_eval_mono pBody hin_k)
          calc
            ((List.range k).flatMap fun j => body (a₀, j)).length + (body (a₀, k)).length
                ≤ k * B + B := Nat.add_le_add h1 h2
            _ = (k + 1) * B := by ring
    have hi_le : i * B ≤ L_in * B := Nat.mul_le_mul_right B (by omega)
    have htot_fm := le_trans (hfm_le i (le_refl i)) hi_le
    have hlhs : (eSt.encode (a₀, acc₀ ++ (List.range i).flatMap fun j => body (a₀, j))).length =
        (ea.encode a₀).length + 2 + acc₀.length +
          ((List.range i).flatMap fun j => body (a₀, j)).length := by
      dsimp [eSt, pairEnc, rawEnc]; simp; omega
    have hrhs : pState.eval (((pairEnc natEnc eSt).encode (n, (a₀, acc₀))).length) =
        L_in + L_in * B := by
      change pState.eval L_in = L_in + L_in * B
      dsimp [pState, B]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    rw [hlhs, hrhs]; omega
  let runLoop := PolyComp.forLoop hstepFn pState hBound
  let initIn : PolyComp ea (pairEnc natEnc eSt) (fun a => (cnt a, (a, []))) :=
    PolyComp.pair hcnt (PolyComp.pair (PolyComp.idComp ea) (PolyComp.const ea rawEnc []))
  PolyComp.congr
    (fun a => by rw [forLoop_eq_iterFrom, hIter_eq, List.nil_append])
    ((initIn.seq runLoop).seq (PolyComp.snd ea rawEnc))

/-! ## 6. List-Scanning Primitives, Unary Arithmetic, `revInvRaw`, and `ctrlExpandRaw` -/

noncomputable def PolyComp.appendRaw {α : Type} {ea : TreeEnc α}
    {f g : α → List CircuitSym}
    (hf : PolyComp ea rawEnc f) (hg : PolyComp ea rawEnc g) :
    PolyComp ea rawEnc (fun a => f a ++ g a) :=
  (PolyComp.pair hf hg).seq rawAppend

noncomputable def PolyComp.consRaw {α : Type} {ea : TreeEnc α}
    (s : CircuitSym) {f : α → List CircuitSym}
    (hf : PolyComp ea rawEnc f) :
    PolyComp ea rawEnc (fun a => s :: f a) :=
  PolyComp.congr (fun _ => rfl) (PolyComp.appendRaw (PolyComp.const ea rawEnc [s]) hf)

def rawHeadEqProg (target : CircuitSym) :
    Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 =>
      .pop .s0 (fun _ x => x)
        (.branch (fun v => decide (v = some (.sym target)))
          (.push .s4 (fun _ => .sym .tick)
            (.load (fun _ => none) (.goto fun _ => .l1)))
          (.load (fun _ => none) (.goto fun _ => .l1)))
  | .l1 => clearStkStmt .s0 id (fun _ o => o) .l1 .l2
  | _ => .halt

abbrev rawHeadEqFinTM2 (target : CircuitSym) : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := rawHeadEqProg target

noncomputable def rawHeadEq (target : CircuitSym) :
    PolyComp rawEnc boolEnc (fun xs => decide (xs.head? = some target)) where
  stkAlphabetFin := fun _ => inferInstance
  toTM2 :=
    { tm := rawHeadEqFinTM2 target
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
      outputsFun := fun xs => by
        let prog := rawHeadEqProg target
        let in0 := List.map (Equiv.refl TreeSym).invFun (rawEnc.encode xs)
        let b := decide (xs.head? = some target)
        let out0 := List.map (Equiv.refl TreeSym).invFun (boolEnc.encode b)
        have hin0 : in0 = xs.map .sym := List.map_id _
        have hout0 : out0 = boolEnc.encode b := List.map_id _
        have h0_stk : (initList (rawHeadEqFinTM2 target) in0).stk .s0 = xs.map .sym := by
          have h1 := initList_stk_eq (rawHeadEqFinTM2 target) in0
          dsimp only [rawHeadEqFinTM2] at h1; exact h1.trans hin0
        cases xs with
        | nil =>
            have hp1 : (flip bind (rawHeadEqFinTM2 target).step)^[1]
                (some (initList (rawHeadEqFinTM2 target) in0)) =
                some ⟨some .l1, none, (initList (rawHeadEqFinTM2 target) in0).stk⟩ := by
              change Turing.TM2.step prog
                ⟨some .l0, none, (initList (rawHeadEqFinTM2 target) in0).stk⟩ = _
              simp only [Turing.TM2.step, prog, rawHeadEqProg, Turing.TM2.stepAux, h0_stk,
                List.map_nil, List.head?_nil, List.tail_nil, reduceCtorEq, decide_false, cond]
              congr 2; funext k
              cases k <;> simp [rawHeadEqFinTM2, initList, Function.update, hin0]
            have hp2 := clearStk_evals prog .s0 id (fun _ o => o)
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l1 .l2 rfl
              [] none (initList (rawHeadEqFinTM2 target) in0).stk rfl (by simpa using h0_stk)
            have hstk_end : Function.update (initList (rawHeadEqFinTM2 target) in0).stk .s0 [] =
                (haltList (rawHeadEqFinTM2 target) out0).stk := by
              funext k
              cases k <;>
                simp [rawHeadEqFinTM2, initList, haltList, Function.update, hout0, b, boolEnc]
            rw [hstk_end] at hp2
            let ev1 : EvalsTo (rawHeadEqFinTM2 target).step
                (initList (rawHeadEqFinTM2 target) in0)
                (some ⟨some .l1, none, (initList (rawHeadEqFinTM2 target) in0).stk⟩) := ⟨1, hp1⟩
            let ev2 : EvalsTo (rawHeadEqFinTM2 target).step
                ⟨some .l1, none, (initList (rawHeadEqFinTM2 target) in0).stk⟩
                (some ⟨some .l2, none, (haltList (rawHeadEqFinTM2 target) out0).stk⟩) := ⟨1, hp2⟩
            let ev3 : EvalsTo (rawHeadEqFinTM2 target).step
                ⟨some .l2, none, (haltList (rawHeadEqFinTM2 target) out0).stk⟩
                (some (haltList (rawHeadEqFinTM2 target) out0)) := ⟨1, rfl⟩
            refine ⟨evalsTo_seq (evalsTo_seq ev1 ev2) ev3, ?_⟩
            simp [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]
        | cons s rest =>
            let S₁ := Function.update
              (Function.update (initList (rawHeadEqFinTM2 target) in0).stk .s0 (rest.map .sym))
              .s4 (boolEnc.encode b)
            have hp1 : (flip bind (rawHeadEqFinTM2 target).step)^[1]
                (some (initList (rawHeadEqFinTM2 target) in0)) =
                some ⟨some .l1, none, S₁⟩ := by
              change Turing.TM2.step prog
                ⟨some .l0, none, (initList (rawHeadEqFinTM2 target) in0).stk⟩ = _
              have hs4_0 : (initList (rawHeadEqFinTM2 target) in0).stk .s4 = [] := rfl
              simp only [Turing.TM2.step, prog, rawHeadEqProg, Turing.TM2.stepAux, h0_stk,
                List.map_cons, List.head?_cons, List.tail_cons]
              by_cases hst : s = target
              · subst hst
                simp only [decide_true, cond]
                congr 2; funext k
                cases k <;> simp [S₁, b, boolEnc, rawHeadEqFinTM2, initList, Function.update]
              · have hne : ¬ (some (TreeSym.sym s) = some (TreeSym.sym target)) := by
                  simp [hst]
                simp only [decide_eq_false hne, cond]
                congr 2; funext k
                cases k <;>
                  simp [S₁, b, boolEnc, hst, rawHeadEqFinTM2, initList, Function.update]
            have hS₁_s0 : S₁ .s0 = rest.map .sym := by
              dsimp [S₁]
              rw [Function.update_of_ne (by decide : Stk5.s0 ≠ .s4), Function.update_self]
            have hp2 := clearStk_evals prog .s0 id (fun _ o => o)
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l1 .l2 rfl
              (rest.map .sym) none S₁ rfl hS₁_s0
            rw [List.length_map] at hp2
            have hstk_end : Function.update S₁ .s0 [] =
                (haltList (rawHeadEqFinTM2 target) out0).stk := by
              funext k
              cases k <;>
                simp [S₁, rawHeadEqFinTM2, initList, haltList, Function.update, hout0]
            rw [hstk_end] at hp2
            let ev1 : EvalsTo (rawHeadEqFinTM2 target).step
                (initList (rawHeadEqFinTM2 target) in0) (some ⟨some .l1, none, S₁⟩) := ⟨1, hp1⟩
            let ev2 : EvalsTo (rawHeadEqFinTM2 target).step ⟨some .l1, none, S₁⟩
                (some ⟨some .l2, none, (haltList (rawHeadEqFinTM2 target) out0).stk⟩) :=
              ⟨rest.length + 1, hp2⟩
            let ev3 : EvalsTo (rawHeadEqFinTM2 target).step
                ⟨some .l2, none, (haltList (rawHeadEqFinTM2 target) out0).stk⟩
                (some (haltList (rawHeadEqFinTM2 target) out0)) := ⟨1, rfl⟩
            refine ⟨evalsTo_seq (evalsTo_seq ev1 ev2) ev3, ?_⟩
            simp only [rawEnc, List.map_cons, List.length_cons, List.length_map,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]
            omega }

def rawTailProg : Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => .pop .s0 (fun _ _ => none) (.goto fun _ => .l1)
  | .l1 => revTransferStmt (Γ := treeStk5Γ) .s0 .s1 id (.sym .sep) id (fun _ o => o) .l1 .l2
  | .l2 => revTransferStmt (Γ := treeStk5Γ) .s1 .s4 id (.sym .sep) id (fun _ o => o) .l2 .l3
  | _ => .halt

abbrev rawTailFinTM2 : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := rawTailProg

noncomputable def rawTail : PolyComp rawEnc rawEnc List.tail where
  stkAlphabetFin := fun _ => inferInstance
  toTM2 :=
    { tm := rawTailFinTM2
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
      outputsFun := fun xs => by
        let in0 := List.map (Equiv.refl TreeSym).invFun (rawEnc.encode xs)
        let out0 := List.map (Equiv.refl TreeSym).invFun (rawEnc.encode xs.tail)
        have hin0 : in0 = xs.map .sym := List.map_id _
        have hout0 : out0 = xs.tail.map .sym := List.map_id _
        have hmap_tail : (xs.map TreeSym.sym).tail = xs.tail.map TreeSym.sym := by
          cases xs <;> rfl
        have h0_stk : (initList rawTailFinTM2 in0).stk .s0 = xs.map .sym := by
          have h1 := initList_stk_eq rawTailFinTM2 in0
          dsimp only [rawTailFinTM2] at h1; exact h1.trans hin0
        let S₁ := Function.update (initList rawTailFinTM2 in0).stk .s0 (xs.tail.map .sym)
        have hp1 : (flip bind rawTailFinTM2.step)^[1] (some (initList rawTailFinTM2 in0)) =
            some ⟨some .l1, none, S₁⟩ := by
          change Turing.TM2.step rawTailProg ⟨some .l0, none, (initList rawTailFinTM2 in0).stk⟩ = _
          simp only [Turing.TM2.step, rawTailProg, Turing.TM2.stepAux, h0_stk, hmap_tail]
          rfl
        have hp2 := revTransfer_evals rawTailProg .s0 .s1 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l1 .l2 rfl
          (xs.tail.map .sym) none S₁ rfl (Function.update_self ..)
        have hs1_1 : S₁ .s1 = [] := rfl
        rw [hs1_1, List.append_nil, List.map_id, List.length_map] at hp2
        let S₂ := Function.update (Function.update S₁ .s0 []) .s1 (xs.tail.map .sym).reverse
        have hp3 := revTransfer_evals rawTailProg .s1 .s4 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
          (xs.tail.map .sym).reverse none S₂ rfl (Function.update_self ..)
        have hs4_2 : S₂ .s4 = [] := rfl
        rw [hs4_2, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse,
          List.length_map] at hp3
        have hstk_end : Function.update (Function.update S₂ .s1 []) .s4 (xs.tail.map .sym) =
            (haltList rawTailFinTM2 out0).stk := by
          funext k
          cases k <;> simp [S₂, S₁, rawTailFinTM2, initList, haltList, Function.update, hout0]
        rw [hstk_end] at hp3
        let ev1 : EvalsTo rawTailFinTM2.step (initList rawTailFinTM2 in0)
            (some ⟨some .l1, none, S₁⟩) := ⟨1, hp1⟩
        let ev2 : EvalsTo rawTailFinTM2.step ⟨some .l1, none, S₁⟩
            (some ⟨some .l2, none, S₂⟩) := ⟨xs.tail.length + 1, hp2⟩
        let ev3 : EvalsTo rawTailFinTM2.step ⟨some .l2, none, S₂⟩
            (some ⟨some .l3, none, (haltList rawTailFinTM2 out0).stk⟩) :=
          ⟨xs.tail.length + 1, hp3⟩
        let ev4 : EvalsTo rawTailFinTM2.step
            ⟨some .l3, none, (haltList rawTailFinTM2 out0).stk⟩
            (some (haltList rawTailFinTM2 out0)) := ⟨1, rfl⟩
        have htl : xs.tail.length ≤ xs.length := by cases xs <;> simp
        refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4, ?_⟩
        simp only [rawEnc, List.length_map, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4]
        omega }

/-- Peek-guarded loop popping the maximal `p`-satisfying prefix of `k_src` onto `k_dst` (in
reverse), leaving `xs.dropWhile p` intact on `k_src`. -/
def popWhileStmt {K Λ : Type} (k_src k_dst : K) (p : TreeSym → Bool) (lbl nextLbl : Λ) :
    Turing.TM2.Stmt (fun _ : K => TreeSym) Λ (Option TreeSym) :=
  .peek k_src (fun _ x => x)
    (.branch (fun v => match v with | some t => p t | none => false)
      (.pop k_src (fun _ x => x)
        (.push k_dst (fun v => v.getD (.sym .sep))
          (.load (fun _ => none) (.goto fun _ => lbl))))
      (.load (fun _ => none) (.goto fun _ => nextLbl)))

lemma popWhile_evals {K : Type} [DecidableEq K] {Λ : Type}
    (M : Λ → Turing.TM2.Stmt (fun _ : K => TreeSym) Λ (Option TreeSym))
    (k_src k_dst : K) (hne : k_src ≠ k_dst) (p : TreeSym → Bool)
    (lbl nextLbl : Λ)
    (hM : M lbl = popWhileStmt k_src k_dst p lbl nextLbl) :
    ∀ (xs : List TreeSym) (S : K → List TreeSym),
      S k_src = xs →
      (flip bind (Turing.TM2.step M))^[(xs.takeWhile p).length + 1]
        (some ⟨some lbl, none, S⟩) =
      some ⟨some nextLbl, none,
        Function.update (Function.update S k_src (xs.dropWhile p))
          k_dst ((xs.takeWhile p).reverse ++ S k_dst)⟩
  | [], S, hS => by
      simp only [List.takeWhile_nil, List.length_nil, Nat.zero_add, Function.iterate_one,
        flip_bind_some, Turing.TM2.step, hM, popWhileStmt, Turing.TM2.stepAux, hS,
        List.head?_nil, cond, List.dropWhile_nil, List.reverse_nil, List.nil_append]
      congr 2; funext k
      by_cases hkd : k = k_dst
      · subst hkd; simp [Function.update]
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd, hS]
        · simp [Function.update, hkd, hks]
  | t :: rest, S, hS => by
      cases hpt : p t
      · simp only [List.takeWhile_cons, hpt, Bool.false_eq_true, ↓reduceIte, List.length_nil,
          Nat.zero_add, Function.iterate_one, flip_bind_some, Turing.TM2.step, hM, popWhileStmt,
          Turing.TM2.stepAux, hS, List.head?_cons, cond, List.dropWhile_cons, List.reverse_nil,
          List.nil_append]
        congr 2; funext k
        by_cases hkd : k = k_dst
        · subst hkd; simp [Function.update]
        · by_cases hks : k = k_src
          · subst hks; simp [Function.update, hkd, hS]
          · simp [Function.update, hkd, hks]
      · simp only [List.takeWhile_cons, hpt, ↓reduceIte, List.length_cons, List.dropWhile_cons]
        rw [show (rest.takeWhile p).length + 1 + 1 = ((rest.takeWhile p).length + 1) + 1 by omega,
          Function.iterate_succ_apply, flip_bind_some]
        simp only [Turing.TM2.step, hM, popWhileStmt, Turing.TM2.stepAux, hS, List.head?_cons,
          hpt, cond, List.tail_cons, Option.getD_some]
        have hd0 : Function.update S k_src rest k_dst = S k_dst :=
          Function.update_of_ne hne.symm ..
        rw [hd0]
        let S' := Function.update (Function.update S k_src rest) k_dst (t :: S k_dst)
        have hS'_src : S' k_src = rest := by
          dsimp [S']; rw [Function.update_of_ne hne, Function.update_self]
        change (flip bind (Turing.TM2.step M))^[(rest.takeWhile p).length + 1]
          (some ⟨some lbl, none, S'⟩) = _
        rw [popWhile_evals M k_src k_dst hne p lbl nextLbl hM rest S' hS'_src]
        congr 2; funext k
        by_cases hkd : k = k_dst
        · subst hkd
          simp [S', Function.update, List.reverse_cons, List.append_assoc]
        · by_cases hks : k = k_src
          · subst hks; simp [Function.update, hkd]
          · simp [S', Function.update, hkd, hks]

def treeSymPred (p : CircuitSym → Bool) : TreeSym → Bool
  | .sym s => p s
  | _ => false

lemma takeWhile_map_sym (p : CircuitSym → Bool) (xs : List CircuitSym) :
    (xs.map TreeSym.sym).takeWhile (treeSymPred p) = (xs.takeWhile p).map TreeSym.sym := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.map_cons, List.takeWhile_cons, treeSymPred]
      by_cases hps : p s = true <;> simp [hps, ih]

lemma dropWhile_map_sym (p : CircuitSym → Bool) (xs : List CircuitSym) :
    (xs.map TreeSym.sym).dropWhile (treeSymPred p) = (xs.dropWhile p).map TreeSym.sym := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.map_cons, List.dropWhile_cons, treeSymPred]
      by_cases hps : p s = true <;> simp [hps, ih]

lemma takeWhile_add_dropWhile_length {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.takeWhile p).length + (xs.dropWhile p).length = xs.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := p) (l := xs))
  simpa only [List.length_append] using h

def rawTakeWhileProg (p : CircuitSym → Bool) :
    Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => popWhileStmt .s0 .s1 (treeSymPred p) .l0 .l1
  | .l1 => clearStkStmt .s0 id (fun _ o => o) .l1 .l2
  | .l2 => revTransferStmt (Γ := treeStk5Γ) .s1 .s4 id (.sym .sep) id (fun _ o => o) .l2 .l3
  | _ => .halt

abbrev rawTakeWhileFinTM2 (p : CircuitSym → Bool) : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := rawTakeWhileProg p

noncomputable def rawTakeWhile (p : CircuitSym → Bool) :
    PolyComp rawEnc rawEnc (List.takeWhile p) where
  stkAlphabetFin := fun _ => inferInstance
  toTM2 :=
    { tm := rawTakeWhileFinTM2 p
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 5
      outputsFun := fun xs => by
        let prog := rawTakeWhileProg p
        let in0 := List.map (Equiv.refl TreeSym).invFun (rawEnc.encode xs)
        let out0 := List.map (Equiv.refl TreeSym).invFun (rawEnc.encode (xs.takeWhile p))
        have hin0 : in0 = xs.map .sym := List.map_id _
        have hout0 : out0 = (xs.takeWhile p).map .sym := List.map_id _
        have h0_stk : (initList (rawTakeWhileFinTM2 p) in0).stk .s0 = xs.map .sym := by
          have h1 := initList_stk_eq (rawTakeWhileFinTM2 p) in0
          dsimp only [rawTakeWhileFinTM2] at h1; exact h1.trans hin0
        have hp1 := popWhile_evals prog .s0 .s1 (by decide) (treeSymPred p) .l0 .l1 rfl
          (xs.map .sym) (initList (rawTakeWhileFinTM2 p) in0).stk h0_stk
        have hs1_0 : (initList (rawTakeWhileFinTM2 p) in0).stk .s1 = [] := rfl
        rw [takeWhile_map_sym, dropWhile_map_sym, hs1_0, List.append_nil, List.length_map] at hp1
        let S₁ := Function.update
          (Function.update (initList (rawTakeWhileFinTM2 p) in0).stk .s0 ((xs.dropWhile p).map .sym))
          .s1 ((xs.takeWhile p).map .sym).reverse
        have hS₁_s0 : S₁ .s0 = (xs.dropWhile p).map .sym := by
          dsimp [S₁]
          rw [Function.update_of_ne (by decide : Stk5.s0 ≠ .s1), Function.update_self]
        have hp2 := clearStk_evals prog .s0 id (fun _ o => o)
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l1 .l2 rfl
          ((xs.dropWhile p).map .sym) none S₁ rfl hS₁_s0
        rw [List.length_map] at hp2
        let S₂ := Function.update S₁ .s0 []
        have hS₂_s1 : S₂ .s1 = ((xs.takeWhile p).map .sym).reverse := by
          dsimp [S₂, S₁]
          rw [Function.update_of_ne (by decide : Stk5.s1 ≠ .s0), Function.update_self]
        have hp3 := revTransfer_evals prog .s1 .s4 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
          ((xs.takeWhile p).map .sym).reverse none S₂ rfl hS₂_s1
        have hs4_2 : S₂ .s4 = [] := rfl
        rw [hs4_2, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse,
          List.length_map] at hp3
        have hstk_end : Function.update (Function.update S₂ .s1 []) .s4
            ((xs.takeWhile p).map .sym) = (haltList (rawTakeWhileFinTM2 p) out0).stk := by
          funext k
          cases k <;> simp [S₂, S₁, rawTakeWhileFinTM2, initList, haltList, Function.update,
            hout0]
        rw [hstk_end] at hp3
        let ev1 : EvalsTo (rawTakeWhileFinTM2 p).step (initList (rawTakeWhileFinTM2 p) in0)
            (some ⟨some .l1, none, S₁⟩) := ⟨(xs.takeWhile p).length + 1, hp1⟩
        let ev2 : EvalsTo (rawTakeWhileFinTM2 p).step ⟨some .l1, none, S₁⟩
            (some ⟨some .l2, none, S₂⟩) := ⟨(xs.dropWhile p).length + 1, hp2⟩
        let ev3 : EvalsTo (rawTakeWhileFinTM2 p).step ⟨some .l2, none, S₂⟩
            (some ⟨some .l3, none, (haltList (rawTakeWhileFinTM2 p) out0).stk⟩) :=
          ⟨(xs.takeWhile p).length + 1, hp3⟩
        let ev4 : EvalsTo (rawTakeWhileFinTM2 p).step
            ⟨some .l3, none, (haltList (rawTakeWhileFinTM2 p) out0).stk⟩
            (some (haltList (rawTakeWhileFinTM2 p) out0)) := ⟨1, rfl⟩
        have hsum := takeWhile_add_dropWhile_length p xs
        refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4, ?_⟩
        simp only [rawEnc, List.length_map, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4]
        omega }

def rawDropWhileProg (p : CircuitSym → Bool) :
    Lbl8 → Turing.TM2.Stmt treeStk5Γ Lbl8 (Option TreeSym)
  | .l0 => popWhileStmt .s0 .s1 (treeSymPred p) .l0 .l1
  | .l1 => clearStkStmt .s1 id (fun _ o => o) .l1 .l2
  | .l2 => revTransferStmt (Γ := treeStk5Γ) .s0 .s2 id (.sym .sep) id (fun _ o => o) .l2 .l3
  | .l3 => revTransferStmt (Γ := treeStk5Γ) .s2 .s4 id (.sym .sep) id (fun _ o => o) .l3 .l4
  | _ => .halt

abbrev rawDropWhileFinTM2 (p : CircuitSym → Bool) : FinTM2 where
  K := Stk5
  k₀ := .s0
  k₁ := .s4
  Γ := treeStk5Γ
  Λ := Lbl8
  main := .l0
  σ := Option TreeSym
  initialState := none
  Γk₀Fin := inferInstance
  m := rawDropWhileProg p

noncomputable def rawDropWhile (p : CircuitSym → Bool) :
    PolyComp rawEnc rawEnc (List.dropWhile p) where
  stkAlphabetFin := fun _ => inferInstance
  toTM2 :=
    { tm := rawDropWhileFinTM2 p
      inputAlphabet := Equiv.refl TreeSym
      outputAlphabet := Equiv.refl TreeSym
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 6
      outputsFun := fun xs => by
        let prog := rawDropWhileProg p
        let in0 := List.map (Equiv.refl TreeSym).invFun (rawEnc.encode xs)
        let out0 := List.map (Equiv.refl TreeSym).invFun (rawEnc.encode (xs.dropWhile p))
        have hin0 : in0 = xs.map .sym := List.map_id _
        have hout0 : out0 = (xs.dropWhile p).map .sym := List.map_id _
        have h0_stk : (initList (rawDropWhileFinTM2 p) in0).stk .s0 = xs.map .sym := by
          have h1 := initList_stk_eq (rawDropWhileFinTM2 p) in0
          dsimp only [rawDropWhileFinTM2] at h1; exact h1.trans hin0
        have hp1 := popWhile_evals prog .s0 .s1 (by decide) (treeSymPred p) .l0 .l1 rfl
          (xs.map .sym) (initList (rawDropWhileFinTM2 p) in0).stk h0_stk
        have hs1_0 : (initList (rawDropWhileFinTM2 p) in0).stk .s1 = [] := rfl
        rw [takeWhile_map_sym, dropWhile_map_sym, hs1_0, List.append_nil, List.length_map] at hp1
        let S₁ := Function.update
          (Function.update (initList (rawDropWhileFinTM2 p) in0).stk .s0 ((xs.dropWhile p).map .sym))
          .s1 ((xs.takeWhile p).map .sym).reverse
        have hp2 := clearStk_evals prog .s1 id (fun _ o => o)
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l1 .l2 rfl
          ((xs.takeWhile p).map .sym).reverse none S₁ rfl (Function.update_self ..)
        rw [List.length_reverse, List.length_map] at hp2
        let S₂ := Function.update S₁ .s1 []
        have hS₂_s0 : S₂ .s0 = (xs.dropWhile p).map .sym := by
          dsimp [S₂, S₁]
          rw [Function.update_of_ne (by decide : Stk5.s0 ≠ .s1),
            Function.update_of_ne (by decide : Stk5.s0 ≠ .s1), Function.update_self]
        have hp3 := revTransfer_evals prog .s0 .s2 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l2 .l3 rfl
          ((xs.dropWhile p).map .sym) none S₂ rfl hS₂_s0
        have hs2_2 : S₂ .s2 = [] := rfl
        rw [hs2_2, List.append_nil, List.map_id, List.length_map] at hp3
        let S₃ := Function.update (Function.update S₂ .s0 []) .s2 ((xs.dropWhile p).map .sym).reverse
        have hp4 := revTransfer_evals prog .s2 .s4 (by decide) id (.sym .sep)
          id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .l3 .l4 rfl
          ((xs.dropWhile p).map .sym).reverse none S₃ rfl (Function.update_self ..)
        have hs4_3 : S₃ .s4 = [] := rfl
        rw [hs4_3, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse,
          List.length_map] at hp4
        have hstk_end : Function.update (Function.update S₃ .s2 []) .s4
            ((xs.dropWhile p).map .sym) = (haltList (rawDropWhileFinTM2 p) out0).stk := by
          funext k
          cases k <;> simp [S₃, S₂, S₁, rawDropWhileFinTM2, initList, haltList, Function.update,
            hout0]
        rw [hstk_end] at hp4
        let ev1 : EvalsTo (rawDropWhileFinTM2 p).step (initList (rawDropWhileFinTM2 p) in0)
            (some ⟨some .l1, none, S₁⟩) := ⟨(xs.takeWhile p).length + 1, hp1⟩
        let ev2 : EvalsTo (rawDropWhileFinTM2 p).step ⟨some .l1, none, S₁⟩
            (some ⟨some .l2, none, S₂⟩) := ⟨(xs.takeWhile p).length + 1, hp2⟩
        let ev3 : EvalsTo (rawDropWhileFinTM2 p).step ⟨some .l2, none, S₂⟩
            (some ⟨some .l3, none, S₃⟩) := ⟨(xs.dropWhile p).length + 1, hp3⟩
        let ev4 : EvalsTo (rawDropWhileFinTM2 p).step ⟨some .l3, none, S₃⟩
            (some ⟨some .l4, none, (haltList (rawDropWhileFinTM2 p) out0).stk⟩) :=
          ⟨(xs.dropWhile p).length + 1, hp4⟩
        let ev5 : EvalsTo (rawDropWhileFinTM2 p).step
            ⟨some .l4, none, (haltList (rawDropWhileFinTM2 p) out0).stk⟩
            (some (haltList (rawDropWhileFinTM2 p) out0)) := ⟨1, rfl⟩
        have hsum := takeWhile_add_dropWhile_length p xs
        refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5, ?_⟩
        simp only [rawEnc, List.length_map, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5]
        omega }

def parseNatFieldFn (xs : List CircuitSym) : ℕ :=
  (xs.takeWhile (· == .tick)).length

def dropNatFieldFn (xs : List CircuitSym) : List CircuitSym :=
  (xs.dropWhile (· == .tick)).tail

def takeStageRawFn (xs : List CircuitSym) : List CircuitSym :=
  xs.takeWhile (· != .stageSep)

def dropStageRawFn (xs : List CircuitSym) : List CircuitSym :=
  (xs.dropWhile (· != .stageSep)).tail

noncomputable def parseNatField : PolyComp rawEnc natEnc parseNatFieldFn :=
  (rawTakeWhile (· == .tick)).seq rawLenPrim

noncomputable def dropNatField : PolyComp rawEnc rawEnc dropNatFieldFn :=
  (rawDropWhile (· == .tick)).seq rawTail

noncomputable def takeStageRaw : PolyComp rawEnc rawEnc takeStageRawFn :=
  rawTakeWhile (· != .stageSep)

noncomputable def dropStageRaw : PolyComp rawEnc rawEnc dropStageRawFn :=
  (rawDropWhile (· != .stageSep)).seq rawTail

@[simp]
lemma parseNatFieldFn_encodeNatField (n : ℕ) (rest : List CircuitSym) :
    parseNatFieldFn (encodeNatField n ++ rest) = n := by
  unfold parseNatFieldFn encodeNatField
  induction n with
  | zero => rfl
  | succ k _ =>
      rw [List.replicate_succ, List.cons_append, List.cons_append, List.takeWhile_cons]
      simp

@[simp]
lemma dropNatFieldFn_encodeNatField (n : ℕ) (rest : List CircuitSym) :
    dropNatFieldFn (encodeNatField n ++ rest) = rest := by
  unfold dropNatFieldFn encodeNatField
  induction n with
  | zero => rfl
  | succ k _ =>
      rw [List.replicate_succ, List.cons_append, List.cons_append, List.dropWhile_cons]
      simp

lemma parseNatFieldFn_le_length (xs : List CircuitSym) :
    parseNatFieldFn xs ≤ xs.length := by
  have h := takeWhile_add_dropWhile_length (· == .tick) xs
  unfold parseNatFieldFn; omega

lemma dropNatFieldFn_length_le (xs : List CircuitSym) :
    (dropNatFieldFn xs).length ≤ xs.length := by
  have h := takeWhile_add_dropWhile_length (· == .tick) xs
  unfold dropNatFieldFn
  cases hdw : xs.dropWhile (· == .tick) with
  | nil => simp
  | cons _ tl => rw [hdw] at h; simp at h ⊢; omega

private lemma encodeNatField_no_stageSep (n : ℕ) :
    ∀ s ∈ encodeNatField n, (s != .stageSep) = true := by
  intro s hs
  unfold encodeNatField at hs
  rcases List.mem_append.mp hs with h1 | h2
  · rw [List.mem_replicate.mp h1 |>.2]; rfl
  · simp only [List.mem_singleton] at h2; subst h2; rfl

private lemma encodeUnivGate_no_stageSep {N : ℕ} (g : UnivGate N) :
    ∀ s ∈ encodeUnivGate g, (s != .stageSep) = true := by
  intro s hs
  cases g <;> simp only [encodeUnivGate, List.mem_cons, List.mem_append] at hs
  all_goals
    rcases hs with rfl | hrest
    · rfl
    · first
      | exact encodeNatField_no_stageSep _ s hrest
      | (rcases hrest with h1 | h2
         · first
           | exact encodeNatField_no_stageSep _ s h1
           | (rcases h1 with ha | hb
              · exact encodeNatField_no_stageSep _ s ha
              · exact encodeNatField_no_stageSep _ s hb)
         · exact encodeNatField_no_stageSep _ s h2)

lemma flatMap_encodeUnivGate_no_stageSep {N : ℕ} (C : List (UnivGate N)) :
    ∀ s ∈ C.flatMap encodeUnivGate, (s != .stageSep) = true := by
  intro s hs
  rcases List.mem_flatMap.mp hs with ⟨g, _, hgs⟩
  exact encodeUnivGate_no_stageSep g s hgs

@[simp]
lemma takeStageRawFn_stage {N : ℕ} (C : List (UnivGate N)) (rest : List CircuitSym) :
    takeStageRawFn (C.flatMap encodeUnivGate ++ (.stageSep :: rest)) =
      C.flatMap encodeUnivGate := by
  unfold takeStageRawFn
  suffices hgen : ∀ l : List CircuitSym, (∀ s ∈ l, (s != .stageSep) = true) →
      (l ++ (.stageSep :: rest)).takeWhile (· != .stageSep) = l from
    hgen _ (flatMap_encodeUnivGate_no_stageSep C)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons s tl ih =>
      intro hall
      have hs : (s != .stageSep) = true := hall s List.mem_cons_self
      rw [List.cons_append, List.takeWhile_cons, hs]
      simp [ih fun x hx => hall x (List.mem_cons_of_mem _ hx)]

@[simp]
lemma dropStageRawFn_stage {N : ℕ} (C : List (UnivGate N)) (rest : List CircuitSym) :
    dropStageRawFn (C.flatMap encodeUnivGate ++ (.stageSep :: rest)) = rest := by
  unfold dropStageRawFn
  suffices hgen : ∀ l : List CircuitSym, (∀ s ∈ l, (s != .stageSep) = true) →
      (l ++ (.stageSep :: rest)).dropWhile (· != .stageSep) = .stageSep :: rest by
    rw [hgen _ (flatMap_encodeUnivGate_no_stageSep C)]; rfl
  intro l
  induction l with
  | nil => intro _; rfl
  | cons s tl ih =>
      intro hall
      have hs : (s != .stageSep) = true := hall s List.mem_cons_self
      rw [List.cons_append, List.dropWhile_cons, hs]
      simp [ih fun x hx => hall x (List.mem_cons_of_mem _ hx)]

/-! ### Unary Arithmetic, Booleans, `testBit`, and `Nat.clog 2` in `PolyComp` -/

lemma iterFrom_const_succ {α : Type} (F : α → α) (s₀ : α) (k : ℕ) :
    iterFrom (fun p : ℕ × α => F p.2) s₀ (k + 1) =
      iterFrom (fun p : ℕ × α => F p.2) (F s₀) k := by
  induction k with
  | zero => rfl
  | succ j ih => dsimp only [iterFrom] at ih ⊢; rw [ih]

noncomputable def natToRaw : PolyComp natEnc rawEnc (fun n => List.replicate n .tick) :=
  finStackReencode (PolyComp.idComp natEnc) _root_.id (fun _ => rfl)
    (fun n => by simp [natEnc, rawEnc, List.map_replicate])

noncomputable def encodeNatFieldComp : PolyComp natEnc rawEnc encodeNatField :=
  PolyComp.appendRaw natToRaw (PolyComp.const natEnc rawEnc [.sep])

noncomputable def natAdd : PolyComp (pairEnc natEnc natEnc) natEnc (fun p => p.1 + p.2) :=
  finStackReencode rawAppend
    (fun p => (List.replicate p.1 .tick, List.replicate p.2 .tick))
    (fun p => by simp [pairEnc, rawEnc, natEnc, List.map_replicate])
    (fun p => by simp [rawEnc, natEnc, List.map_replicate])

noncomputable def PolyComp.add {α : Type} {ea : TreeEnc α} {f g : α → ℕ}
    (hf : PolyComp ea natEnc f) (hg : PolyComp ea natEnc g) :
    PolyComp ea natEnc (fun a => f a + g a) :=
  (PolyComp.pair hf hg).seq natAdd

lemma length_flatMap_range_replicate (a b : ℕ) :
    ((List.range a).flatMap fun _ => List.replicate b CircuitSym.tick).length = a * b := by
  induction a with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih, List.length_replicate]
      ring

noncomputable def natMul : PolyComp (pairEnc natEnc natEnc) natEnc (fun p => p.1 * p.2) :=
  let repSnd : PolyComp (pairEnc (pairEnc natEnc natEnc) natEnc) rawEnc
      (fun q => List.replicate q.1.2 .tick) :=
    ((PolyComp.fst (pairEnc natEnc natEnc) natEnc).seq (PolyComp.snd natEnc natEnc)).seq natToRaw
  PolyComp.congr (fun p => length_flatMap_range_replicate p.1 p.2)
    ((PolyComp.flatMapRange (PolyComp.fst natEnc natEnc) repSnd).seq rawLenPrim)

noncomputable def PolyComp.mul {α : Type} {ea : TreeEnc α} {f g : α → ℕ}
    (hf : PolyComp ea natEnc f) (hg : PolyComp ea natEnc g) :
    PolyComp ea natEnc (fun a => f a * g a) :=
  (PolyComp.pair hf hg).seq natMul

noncomputable def natPred : PolyComp natEnc natEnc (fun n => n - 1) :=
  finStackReencode rawTail
    (fun n => List.replicate n .tick)
    (fun n => by simp [rawEnc, natEnc, List.map_replicate])
    (fun n => by cases n <;> simp [rawEnc, natEnc, List.replicate_succ, List.map_replicate])

noncomputable def natSub : PolyComp (pairEnc natEnc natEnc) natEnc (fun p => p.1 - p.2) :=
  let stepPred : PolyComp (pairEnc natEnc natEnc) natEnc (fun q => q.2 - 1) :=
    (PolyComp.snd natEnc natEnc).seq natPred
  have hIter : ∀ (a i : ℕ), iterFrom (fun q : ℕ × ℕ => q.2 - 1) a i = a - i := by
    intro a i
    induction i with
    | zero => simp [iterFrom]
    | succ k ih => dsimp [iterFrom]; rw [ih]; omega
  have hBound : ∀ (n s₀ i : ℕ), i ≤ n →
      (natEnc.encode (iterFrom (fun q : ℕ × ℕ => q.2 - 1) s₀ i)).length ≤
        (Polynomial.X : Polynomial ℕ).eval (((pairEnc natEnc natEnc).encode (n, s₀)).length) := by
    intro n s₀ i _
    rw [hIter s₀ i]
    dsimp [pairEnc, natEnc]
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil,
      Polynomial.eval_X]
    omega
  PolyComp.congr
    (fun p => by
      change _root_.TruthMines.PerfectCompletenessQPCP.forLoop (fun q : ℕ × ℕ => q.2 - 1)
          (p.2, p.1) = p.1 - p.2
      rw [forLoop_eq_iterFrom, hIter])
    ((PolyComp.swap natEnc natEnc).seq (PolyComp.forLoop stepPred Polynomial.X hBound))

noncomputable def PolyComp.sub {α : Type} {ea : TreeEnc α} {f g : α → ℕ}
    (hf : PolyComp ea natEnc f) (hg : PolyComp ea natEnc g) :
    PolyComp ea natEnc (fun a => f a - g a) :=
  (PolyComp.pair hf hg).seq natSub

noncomputable def natIsPos : PolyComp natEnc boolEnc (fun n => decide (0 < n)) :=
  PolyComp.congr
    (fun n => by cases n <;> simp [List.replicate_succ])
    (natToRaw.seq (rawHeadEq .tick))

noncomputable def boolToNat : PolyComp boolEnc natEnc (fun b => if b then 1 else 0) :=
  finStackReencode (PolyComp.idComp boolEnc) _root_.id (fun _ => rfl)
    (fun b => by cases b <;> rfl)

noncomputable def boolNot : PolyComp boolEnc boolEnc Bool.not :=
  PolyComp.congr
    (fun b => by cases b <;> rfl)
    (((PolyComp.pair (PolyComp.const boolEnc natEnc 1) boolToNat).seq natSub).seq natIsPos)

noncomputable def boolAnd : PolyComp (pairEnc boolEnc boolEnc) boolEnc (fun p => p.1 && p.2) :=
  PolyComp.congr (fun p => by cases p.1 <;> simp)
    (PolyComp.ite (PolyComp.fst boolEnc boolEnc)
      (PolyComp.snd boolEnc boolEnc) (PolyComp.const _ boolEnc false))

noncomputable def natLt : PolyComp (pairEnc natEnc natEnc) boolEnc (fun p => decide (p.1 < p.2)) :=
  PolyComp.congr (fun _ => by simp)
    (((PolyComp.swap natEnc natEnc).seq natSub).seq natIsPos)

noncomputable def natLe : PolyComp (pairEnc natEnc natEnc) boolEnc (fun p => decide (p.1 ≤ p.2)) :=
  PolyComp.congr
    (fun p => by
      by_cases h : p.1 ≤ p.2
      · have hnot : ¬ (p.2 < p.1) := Nat.not_lt.mpr h
        simp [h, hnot]
      · have hlt : p.2 < p.1 := Nat.lt_of_not_ge h
        simp [h, hlt])
    (((PolyComp.swap natEnc natEnc).seq natLt).seq boolNot)

noncomputable def natMin : PolyComp (pairEnc natEnc natEnc) natEnc (fun p => min p.1 p.2) :=
  PolyComp.congr
    (fun p => by
      rw [Nat.min_def]
      by_cases h : p.1 ≤ p.2 <;> simp [h])
    (PolyComp.ite natLe (PolyComp.fst natEnc natEnc) (PolyComp.snd natEnc natEnc))

noncomputable def natDivMod2 :
    PolyComp natEnc (pairEnc natEnc boolEnc) (fun n => (n / 2, decide (n % 2 = 1))) :=
  let eSt := pairEnc natEnc boolEnc
  let stepFn : ℕ × (ℕ × Bool) → ℕ × Bool :=
    fun p => if p.2.2 then (p.2.1 + 1, false) else (p.2.1, true)
  let pSt := PolyComp.snd natEnc eSt
  let pQ := pSt.seq (PolyComp.fst natEnc boolEnc)
  let pB := pSt.seq (PolyComp.snd natEnc boolEnc)
  let hstep : PolyComp (pairEnc natEnc eSt) eSt stepFn :=
    PolyComp.ite pB
      (PolyComp.pair (PolyComp.add pQ (PolyComp.const _ natEnc 1))
        (PolyComp.const _ boolEnc false))
      (PolyComp.pair pQ (PolyComp.const _ boolEnc true))
  have hIter : ∀ i : ℕ, iterFrom stepFn (0, false) i = (i / 2, decide (i % 2 = 1)) := by
    intro i
    induction i with
    | zero => rfl
    | succ k ih =>
        dsimp only [iterFrom, stepFn]
        rw [ih]
        by_cases hk : k % 2 = 1
        · simp only [hk, decide_true, ↓reduceIte]
          have hne : (k + 1) % 2 ≠ 1 := by omega
          exact Prod.ext (by omega) (by simp [hne])
        · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
          have heq : (k + 1) % 2 = 1 := by omega
          exact Prod.ext (by omega) (by simp [heq])
  have hStep_len : ∀ (q : ℕ) (b : Bool) (i : ℕ),
      (iterFrom stepFn (q, b) i).1 ≤ q + i := by
    intro q b i
    induction i with
    | zero => simp [iterFrom]
    | succ k ih =>
        let st := iterFrom stepFn (q, b) k
        have hst : st.1 ≤ q + k := ih
        change (if st.2 then (st.1 + 1, false) else (st.1, true)).1 ≤ q + (k + 1)
        cases st.2 <;> dsimp <;> omega
  have hBound : ∀ (n : ℕ) (s₀ : ℕ × Bool) (i : ℕ), i ≤ n →
      (eSt.encode (iterFrom stepFn s₀ i)).length ≤
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 : Polynomial ℕ).eval
          (((pairEnc natEnc eSt).encode (n, s₀)).length) := by
    intro n ⟨q₀, b₀⟩ i hi
    have hq := hStep_len q₀ b₀ i
    have hb_len : ∀ b : Bool, (boolEnc.encode b).length ≤ 1 := by rintro (_ | _) <;> simp [boolEnc]
    have h1 := hb_len (iterFrom stepFn (q₀, b₀) i).2
    dsimp [eSt, pairEnc, natEnc]
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  PolyComp.congr
    (fun n => by
      change _root_.TruthMines.PerfectCompletenessQPCP.forLoop stepFn (n, (0, false)) = _
      rw [forLoop_eq_iterFrom, hIter])
    ((PolyComp.pair (PolyComp.idComp natEnc) (PolyComp.const natEnc eSt (0, false))).seq
      (PolyComp.forLoop hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) hBound))

noncomputable def natDiv2 : PolyComp natEnc natEnc (· / 2) :=
  natDivMod2.seq (PolyComp.fst natEnc boolEnc)

noncomputable def natOdd : PolyComp natEnc boolEnc (fun n => decide (n % 2 = 1)) :=
  natDivMod2.seq (PolyComp.snd natEnc boolEnc)

lemma testBit_eq_iter_div2 (m k : ℕ) :
    m.testBit k = decide ((iterFrom (fun q : ℕ × ℕ => q.2 / 2) m k) % 2 = 1) := by
  induction k generalizing m with
  | zero =>
      dsimp only [iterFrom]
      rw [Nat.testBit_zero]
      by_cases h : m % 2 = 1
      · simp [h]
      · have h0 : m % 2 = 0 := by omega
        simp [h0]
  | succ j ih =>
      rw [Nat.testBit_succ, ih (m / 2), iterFrom_const_succ (· / 2) m j]

noncomputable def natTestBit :
    PolyComp (pairEnc natEnc natEnc) boolEnc (fun p => p.1.testBit p.2) :=
  let stepDiv2 : PolyComp (pairEnc natEnc natEnc) natEnc (fun q => q.2 / 2) :=
    (PolyComp.snd natEnc natEnc).seq natDiv2
  have hLe : ∀ (s₀ i : ℕ), iterFrom (fun q : ℕ × ℕ => q.2 / 2) s₀ i ≤ s₀ := by
    intro s₀ i
    induction i with
    | zero => exact le_refl s₀
    | succ l ih => dsimp only [iterFrom]; exact le_trans (Nat.div_le_self _ _) ih
  have hBound : ∀ (n s₀ i : ℕ), i ≤ n →
      (natEnc.encode (iterFrom (fun q : ℕ × ℕ => q.2 / 2) s₀ i)).length ≤
        (Polynomial.X : Polynomial ℕ).eval (((pairEnc natEnc natEnc).encode (n, s₀)).length) := by
    intro n s₀ i _
    have h1 := hLe s₀ i
    dsimp [pairEnc, natEnc]
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil,
      Polynomial.eval_X]
    omega
  PolyComp.congr
    (fun p => by
      change decide ((_root_.TruthMines.PerfectCompletenessQPCP.forLoop
        (fun q : ℕ × ℕ => q.2 / 2) (p.2, p.1)) % 2 = 1) = p.1.testBit p.2
      rw [forLoop_eq_iterFrom, ← testBit_eq_iter_div2])
    (((PolyComp.swap natEnc natEnc).seq (PolyComp.forLoop stepDiv2 Polynomial.X hBound)).seq
      natOdd)

def clog2StepBody (s : ℕ × ℕ) : ℕ × ℕ :=
  if decide (1 < s.1) then ((s.1 + 1) / 2, s.2 + 1) else s

lemma clog2_iterFrom_eq :
    ∀ (m k acc : ℕ), m ≤ k →
      (iterFrom (fun p : ℕ × (ℕ × ℕ) => clog2StepBody p.2) (m, acc) k).2 =
        acc + Nat.clog 2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro k acc hmk
      by_cases hm : 1 < m
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [iterFrom_const_succ clog2StepBody (m, acc) k']
        have hstep : clog2StepBody (m, acc) = ((m + 1) / 2, acc + 1) := by
          dsimp [clog2StepBody]; simp [hm]
        rw [hstep]
        have hlt : (m + 1) / 2 < m := by omega
        have hle_k' : (m + 1) / 2 ≤ k' := by omega
        rw [ih ((m + 1) / 2) hlt k' (acc + 1) hle_k',
          Nat.clog_of_one_lt (by decide : 1 < 2) hm]
        simp only [show m + 2 - 1 = m + 1 by omega]
        omega
      · have hclog0 : Nat.clog 2 m = 0 := by
          rw [Nat.clog]; simp [hm]
        have hfix : ∀ l : ℕ,
            iterFrom (fun p : ℕ × (ℕ × ℕ) => clog2StepBody p.2) (m, acc) l = (m, acc) := by
          intro l
          induction l with
          | zero => rfl
          | succ l' ihl =>
              change clog2StepBody (iterFrom _ (m, acc) l') = (m, acc)
              rw [ihl]; dsimp [clog2StepBody]; simp [hm]
        rw [hfix k, hclog0, Nat.add_zero]

noncomputable def natClog2 : PolyComp natEnc natEnc (Nat.clog 2) :=
  let eSt := pairEnc natEnc natEnc
  let pSt := PolyComp.snd natEnc eSt
  let pCur := pSt.seq (PolyComp.fst natEnc natEnc)
  let pAcc := pSt.seq (PolyComp.snd natEnc natEnc)
  let hgt1 : PolyComp (pairEnc natEnc eSt) boolEnc (fun p => decide (1 < p.2.1)) :=
    (PolyComp.pair (PolyComp.const _ natEnc 1) pCur).seq natLt
  let hstep : PolyComp (pairEnc natEnc eSt) eSt (fun p => clog2StepBody p.2) :=
    PolyComp.ite hgt1
      (PolyComp.pair
        ((PolyComp.add pCur (PolyComp.const _ natEnc 1)).seq natDiv2)
        (PolyComp.add pAcc (PolyComp.const _ natEnc 1)))
      pSt
  have hInv : ∀ (cur₀ acc₀ i : ℕ),
      (iterFrom (fun p : ℕ × (ℕ × ℕ) => clog2StepBody p.2) (cur₀, acc₀) i).1 ≤ cur₀ ∧
      (iterFrom (fun p : ℕ × (ℕ × ℕ) => clog2StepBody p.2) (cur₀, acc₀) i).2 ≤ acc₀ + i := by
    intro cur₀ acc₀ i
    induction i with
    | zero => simp [iterFrom]
    | succ k ih =>
        let st := iterFrom (fun p : ℕ × (ℕ × ℕ) => clog2StepBody p.2) (cur₀, acc₀) k
        have hst1 : st.1 ≤ cur₀ := ih.1
        have hst2 : st.2 ≤ acc₀ + k := ih.2
        change (if decide (1 < st.1) then ((st.1 + 1) / 2, st.2 + 1) else st).1 ≤ cur₀ ∧
          (if decide (1 < st.1) then ((st.1 + 1) / 2, st.2 + 1) else st).2 ≤ acc₀ + (k + 1)
        by_cases h : 1 < st.1
        · simp only [decide_eq_true h, ↓reduceIte]; omega
        · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega
  have hBound : ∀ (n : ℕ) (s₀ : ℕ × ℕ) (i : ℕ), i ≤ n →
      (eSt.encode (iterFrom (fun p : ℕ × (ℕ × ℕ) => clog2StepBody p.2) s₀ i)).length ≤
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 : Polynomial ℕ).eval
          (((pairEnc natEnc eSt).encode (n, s₀)).length) := by
    intro n ⟨cur₀, acc₀⟩ i hi
    obtain ⟨h1, h2⟩ := hInv cur₀ acc₀ i
    dsimp [eSt, pairEnc, natEnc]
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  PolyComp.congr
    (fun n => by
      change (_root_.TruthMines.PerfectCompletenessQPCP.forLoop
        (fun p : ℕ × (ℕ × ℕ) => clog2StepBody p.2) (n, (n, 0))).2 = _
      rw [forLoop_eq_iterFrom, clog2_iterFrom_eq n n 0 (le_refl n), Nat.zero_add])
    (((PolyComp.pair (PolyComp.idComp natEnc)
        (PolyComp.pair (PolyComp.idComp natEnc) (PolyComp.const natEnc natEnc 0))).seq
      (PolyComp.forLoop hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) hBound)).seq
      (PolyComp.snd natEnc natEnc))

noncomputable def boolListHeadTrue :
    PolyComp boolListEnc boolEnc (fun xs => decide (xs.head? = some true)) :=
  finStackReencode (rawHeadEq .tick)
    (fun xs => xs.map fun b => if b then CircuitSym.tick else CircuitSym.sep)
    (fun xs => by
      dsimp [rawEnc, boolListEnc]
      rw [List.map_map]; congr 1; funext b; cases b <;> rfl)
    (fun xs => by
      cases xs with
      | nil => rfl
      | cons b _ => cases b <;> rfl)

/-! ### Serialized Gate Emitters, `revInvRaw`, and `ctrlExpandRaw` -/

def rawGate1 (op : CircuitSym) (a : ℕ) : List CircuitSym :=
  op :: encodeNatField a

def rawGate2 (op : CircuitSym) (a b : ℕ) : List CircuitSym :=
  op :: (encodeNatField a ++ encodeNatField b)

def rawGate3 (op : CircuitSym) (a b c : ℕ) : List CircuitSym :=
  op :: (encodeNatField a ++ encodeNatField b ++ encodeNatField c)

noncomputable def PolyComp.gate1 {α : Type} {ea : TreeEnc α}
    (op : CircuitSym) {a : α → ℕ} (ha : PolyComp ea natEnc a) :
    PolyComp ea rawEnc (fun x => rawGate1 op (a x)) :=
  PolyComp.consRaw op (ha.seq encodeNatFieldComp)

noncomputable def PolyComp.gate2 {α : Type} {ea : TreeEnc α}
    (op : CircuitSym) {a b : α → ℕ}
    (ha : PolyComp ea natEnc a) (hb : PolyComp ea natEnc b) :
    PolyComp ea rawEnc (fun x => rawGate2 op (a x) (b x)) :=
  PolyComp.consRaw op (PolyComp.appendRaw (ha.seq encodeNatFieldComp) (hb.seq encodeNatFieldComp))

noncomputable def PolyComp.gate3 {α : Type} {ea : TreeEnc α}
    (op : CircuitSym) {a b c : α → ℕ}
    (ha : PolyComp ea natEnc a) (hb : PolyComp ea natEnc b) (hc : PolyComp ea natEnc c) :
    PolyComp ea rawEnc (fun x => rawGate3 op (a x) (b x) (c x)) :=
  PolyComp.consRaw op
    (PolyComp.appendRaw
      (PolyComp.appendRaw (ha.seq encodeNatFieldComp) (hb.seq encodeNatFieldComp))
      (hc.seq encodeNatFieldComp))

lemma rawGate1_length (op : CircuitSym) (a : ℕ) :
    (rawGate1 op a).length = a + 2 := by
  simp [rawGate1, encodeNatField]

lemma rawGate2_length (op : CircuitSym) (a b : ℕ) :
    (rawGate2 op a b).length = a + b + 3 := by
  simp [rawGate2, encodeNatField]; omega

lemma rawGate3_length (op : CircuitSym) (a b c : ℕ) :
    (rawGate3 op a b c).length = a + b + c + 4 := by
  simp [rawGate3, encodeNatField]; omega

lemma length_le_flatMap_encodeUnivGate {N : ℕ} (C : List (UnivGate N)) :
    C.length ≤ (C.flatMap encodeUnivGate).length := by
  induction C with
  | nil => simp
  | cons g rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hg : 1 ≤ (encodeUnivGate g).length := by cases g <;> simp [encodeUnivGate]
      omega

lemma invertUnivGate_invol {N : ℕ} (g : UnivGate N) :
    invertUnivGate (invertUnivGate g) = g := by
  cases g <;> rfl

lemma invertUnivCircuit_invol {N : ℕ} (C : List (UnivGate N)) :
    invertUnivCircuit (invertUnivCircuit C) = C := by
  unfold invertUnivCircuit
  have h : (invertUnivGate (N := N) ∘ invertUnivGate) = _root_.id := by
    funext g; exact invertUnivGate_invol g
  rw [List.map_reverse, List.map_map, h, List.map_id, List.reverse_reverse]

lemma invertUnivCircuit_append {N : ℕ} (A B : List (UnivGate N)) :
    invertUnivCircuit (A ++ B) = invertUnivCircuit B ++ invertUnivCircuit A := by
  simp [invertUnivCircuit, List.map_append]

lemma invertUnivCircuit_ctrlUnivGate {K N : ℕ}
    (ctrl scr : Fin N) (hcs : ctrl ≠ scr)
    (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (g : UnivGate K) :
    invertUnivCircuit (ctrlUnivGate ctrl scr hcs wires hctrl hscr g) =
      ctrlUnivGate ctrl scr hcs wires hctrl hscr (invertUnivGate g) := by
  cases g <;> rfl

lemma invertUnivCircuit_ctrlUnivCircuit {K N : ℕ}
    (ctrl scr : Fin N) (hcs : ctrl ≠ scr)
    (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (C : List (UnivGate K)) :
    invertUnivCircuit (ctrlUnivCircuit ctrl scr hcs wires hctrl hscr C) =
      ctrlUnivCircuit ctrl scr hcs wires hctrl hscr (invertUnivCircuit C) := by
  induction C with
  | nil => rfl
  | cons g rest ih =>
      simp only [ctrlUnivCircuit, List.flatMap_cons]
      rw [invertUnivCircuit_append]
      change invertUnivCircuit (ctrlUnivCircuit ctrl scr hcs wires hctrl hscr rest) ++
          invertUnivCircuit (ctrlUnivGate ctrl scr hcs wires hctrl hscr g) = _
      rw [ih, invertUnivCircuit_ctrlUnivGate]
      unfold invertUnivCircuit ctrlUnivCircuit
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]

lemma expandTemplateStepToUniv_invertTemplateStep {q N : ℕ}
    (D : GateAdaptiveVerifier q) (scr : Fin N) (step : TemplateStep q D.L D.w N) :
    expandTemplateStepToUniv D scr (invertTemplateStep step) =
      invertUnivCircuit (expandTemplateStepToUniv D scr step) := by
  cases step with
  | hadamard _ => rfl
  | pauliX _ => rfl
  | pauliZ _ => rfl
  | cnot _ _ _ => rfl
  | toffoli _ _ _ _ _ _ => rfl
  | ctrlStage t inv ctrl wires hcw =>
      by_cases hcs : ctrl ≠ scr
      · by_cases hscr : ∀ i, wires i ≠ scr
        · cases inv
          · simp only [invertTemplateStep, expandTemplateStepToUniv,
              Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              dite_eq_left_of_eq_true (eq_true hcs), dite_eq_left_of_eq_true (eq_true hscr)]
            exact (invertUnivCircuit_ctrlUnivCircuit ctrl scr hcs wires hcw hscr _).symm
          · simp only [invertTemplateStep, expandTemplateStepToUniv,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              dite_eq_left_of_eq_true (eq_true hcs), dite_eq_left_of_eq_true (eq_true hscr)]
            rw [invertUnivCircuit_ctrlUnivCircuit, invertUnivCircuit_invol]
        · simp [invertTemplateStep, expandTemplateStepToUniv, hcs, hscr, invertUnivCircuit]
      · simp [invertTemplateStep, expandTemplateStepToUniv, hcs, invertUnivCircuit]

theorem expandTemplateCircuitToUniv_invertTemplateCircuit {q N : ℕ}
    (D : GateAdaptiveVerifier q) (scr : Fin N) (C : TemplateCircuit q D.L D.w N) :
    expandTemplateCircuitToUniv D scr (invertTemplateCircuit C) =
      invertUnivCircuit (expandTemplateCircuitToUniv D scr C) := by
  induction C with
  | nil => rfl
  | cons g rest ih =>
      have h1 : invertTemplateCircuit (g :: rest) =
          invertTemplateCircuit rest ++ [invertTemplateStep g] := by
        simp [invertTemplateCircuit]
      have h2 : expandTemplateCircuitToUniv D scr (invertTemplateCircuit (g :: rest)) =
          expandTemplateCircuitToUniv D scr (invertTemplateCircuit rest) ++
            expandTemplateStepToUniv D scr (invertTemplateStep g) := by
        rw [h1]
        simp [expandTemplateCircuitToUniv]
      have h3 : expandTemplateCircuitToUniv D scr (g :: rest) =
          expandTemplateStepToUniv D scr g ++ expandTemplateCircuitToUniv D scr rest := by
        simp [expandTemplateCircuitToUniv]
      rw [h2, h3, ih, invertUnivCircuit_append, expandTemplateStepToUniv_invertTemplateStep]

def hasNoCtrlStage {q L w N : ℕ} : TemplateStep q L w N → Bool
  | .ctrlStage _ _ _ _ _ => false
  | _ => true

lemma invertTemplateCircuit_eq_reverse_of_noCtrlStage {q L w N : ℕ}
    (C : TemplateCircuit q L w N) (h : ∀ g ∈ C, hasNoCtrlStage g = true) :
    invertTemplateCircuit C = C.reverse := by
  induction C with
  | nil => rfl
  | cons g rest ih =>
      have hg : invertTemplateStep g = g := by
        have hg0 := h g List.mem_cons_self
        cases g <;> simp [hasNoCtrlStage, invertTemplateStep] at hg0 ⊢
      unfold invertTemplateCircuit
      rw [List.reverse_cons, List.map_append, List.map_singleton, hg]
      congr 1
      exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem expandTemplateCircuitToUniv_reverse_of_noCtrlStage {q N : ℕ}
    (D : GateAdaptiveVerifier q) (scr : Fin N) (C : TemplateCircuit q D.L D.w N)
    (h : ∀ g ∈ C, hasNoCtrlStage g = true) :
    expandTemplateCircuitToUniv D scr C.reverse =
      invertUnivCircuit (expandTemplateCircuitToUniv D scr C) := by
  rw [← invertTemplateCircuit_eq_reverse_of_noCtrlStage C h,
    expandTemplateCircuitToUniv_invertTemplateCircuit]

/-- Single step of serialized circuit reversal and gate-by-gate inversion. -/
def revInvStepFn (st : List CircuitSym × List CircuitSym) :
    List CircuitSym × List CircuitSym :=
  let rem := st.1
  let acc := st.2
  let r1 := rem.tail
  let a1 := parseNatFieldFn r1
  let d1 := dropNatFieldFn r1
  let a2 := parseNatFieldFn d1
  let d2 := dropNatFieldFn d1
  let a3 := parseNatFieldFn d2
  let d3 := dropNatFieldFn d2
  if decide (rem.head? = some .opH) then (d1, rawGate1 .opH a1 ++ acc)
  else if decide (rem.head? = some .opS) then (d1, rawGate1 .opSdg a1 ++ acc)
  else if decide (rem.head? = some .opSdg) then (d1, rawGate1 .opS a1 ++ acc)
  else if decide (rem.head? = some .opT) then (d1, rawGate1 .opTdg a1 ++ acc)
  else if decide (rem.head? = some .opTdg) then (d1, rawGate1 .opT a1 ++ acc)
  else if decide (rem.head? = some .opX) then (d1, rawGate1 .opX a1 ++ acc)
  else if decide (rem.head? = some .opZ) then (d1, rawGate1 .opZ a1 ++ acc)
  else if decide (rem.head? = some .opCNOT) then (d2, rawGate2 .opCNOT a1 a2 ++ acc)
  else if decide (rem.head? = some .opToffoli) then (d3, rawGate3 .opToffoli a1 a2 a3 ++ acc)
  else ([], acc)

lemma revInvStepFn_lengths (st : List CircuitSym × List CircuitSym) :
    (revInvStepFn st).1.length ≤ st.1.length ∧
    (revInvStepFn st).2.length ≤ st.2.length + (3 * st.1.length + 4) := by
  rcases st with ⟨rem, acc⟩
  have hr1 : rem.tail.length ≤ rem.length := by cases rem <;> simp
  have hd1 : (dropNatFieldFn rem.tail).length ≤ rem.length :=
    le_trans (dropNatFieldFn_length_le _) hr1
  have hd2 : (dropNatFieldFn (dropNatFieldFn rem.tail)).length ≤ rem.length :=
    le_trans (dropNatFieldFn_length_le _) hd1
  have hd3 : (dropNatFieldFn (dropNatFieldFn (dropNatFieldFn rem.tail))).length ≤ rem.length :=
    le_trans (dropNatFieldFn_length_le _) hd2
  have ha1 : parseNatFieldFn rem.tail ≤ rem.length :=
    le_trans (parseNatFieldFn_le_length _) hr1
  have ha2 : parseNatFieldFn (dropNatFieldFn rem.tail) ≤ rem.length :=
    le_trans (parseNatFieldFn_le_length _) hd1
  have ha3 : parseNatFieldFn (dropNatFieldFn (dropNatFieldFn rem.tail)) ≤ rem.length :=
    le_trans (parseNatFieldFn_le_length _) hd2
  dsimp only [revInvStepFn]
  repeat' split_ifs
  all_goals
    simp only [List.length_append, List.length_nil, rawGate1_length, rawGate2_length,
      rawGate3_length]
    exact ⟨by omega, by omega⟩

private lemma revInvStepFn_gate {N : ℕ} (g : UnivGate N) (rest acc : List CircuitSym) :
    revInvStepFn (encodeUnivGate g ++ rest, acc) =
      (rest, encodeUnivGate (invertUnivGate g) ++ acc) := by
  cases g <;>
    simp only [revInvStepFn, encodeUnivGate, invertUnivGate, rawGate1, rawGate2, rawGate3,
      List.cons_append, List.append_assoc, List.head?_cons, List.tail_cons, Option.some.injEq,
      reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      parseNatFieldFn_encodeNatField, dropNatFieldFn_encodeNatField]

def revInvRawFn (raw : List CircuitSym) : List CircuitSym :=
  (_root_.TruthMines.PerfectCompletenessQPCP.forLoop
    (fun p : ℕ × (List CircuitSym × List CircuitSym) => revInvStepFn p.2)
    (raw.length, (raw, []))).2

theorem revInvRawFn_spec {N : ℕ} (C : List (UnivGate N)) :
    revInvRawFn (C.flatMap encodeUnivGate) = (invertUnivCircuit C).flatMap encodeUnivGate := by
  suffices hgen : ∀ (D : List (UnivGate N)) (k : ℕ) (acc : List CircuitSym),
      D.length ≤ k →
      iterFrom (fun p : ℕ × (List CircuitSym × List CircuitSym) => revInvStepFn p.2)
        (D.flatMap encodeUnivGate, acc) k =
      ([], (invertUnivCircuit D).flatMap encodeUnivGate ++ acc) by
    unfold revInvRawFn
    rw [forLoop_eq_iterFrom, hgen C _ [] (length_le_flatMap_encodeUnivGate C), List.append_nil]
  intro D
  induction D with
  | nil =>
      intro k acc _
      induction k with
      | zero => simp [iterFrom, invertUnivCircuit]
      | succ j ih =>
          rw [iterFrom_const_succ]
          exact ih (Nat.zero_le _)
  | cons g rest ih =>
      intro k acc hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
      rw [iterFrom_const_succ, List.flatMap_cons, revInvStepFn_gate,
        ih k' _ (by simp at hk; omega)]
      unfold invertUnivCircuit
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

noncomputable def revInvRaw : PolyComp rawEnc rawEnc revInvRawFn :=
  let eSt := pairEnc rawEnc rawEnc
  let pSt := PolyComp.snd natEnc eSt
  let pRem := pSt.seq (PolyComp.fst rawEnc rawEnc)
  let pAcc := pSt.seq (PolyComp.snd rawEnc rawEnc)
  let pR1 := pRem.seq rawTail
  let pA1 := pR1.seq parseNatField
  let pD1 := pR1.seq dropNatField
  let pA2 := pD1.seq parseNatField
  let pD2 := pD1.seq dropNatField
  let pA3 := pD2.seq parseNatField
  let pD3 := pD2.seq dropNatField
  let br1 {fEls : (ℕ × (List CircuitSym × List CircuitSym)) → List CircuitSym × List CircuitSym}
      (op outOp : CircuitSym)
      (els : PolyComp (pairEnc natEnc eSt) eSt fEls) :=
    PolyComp.ite (pRem.seq (rawHeadEq op))
      (PolyComp.pair pD1 (PolyComp.appendRaw (PolyComp.gate1 outOp pA1) pAcc)) els
  let hBase : PolyComp (pairEnc natEnc eSt) eSt (fun p => ([], p.2.2)) :=
    PolyComp.pair (PolyComp.const _ rawEnc []) pAcc
  let hTof :=
    PolyComp.ite (pRem.seq (rawHeadEq .opToffoli))
      (PolyComp.pair pD3 (PolyComp.appendRaw (PolyComp.gate3 .opToffoli pA1 pA2 pA3) pAcc))
      hBase
  let hCnot :=
    PolyComp.ite (pRem.seq (rawHeadEq .opCNOT))
      (PolyComp.pair pD2 (PolyComp.appendRaw (PolyComp.gate2 .opCNOT pA1 pA2) pAcc))
      hTof
  let hstep : PolyComp (pairEnc natEnc eSt) eSt (fun p => revInvStepFn p.2) :=
    br1 .opH .opH (br1 .opS .opSdg (br1 .opSdg .opS (br1 .opT .opTdg
      (br1 .opTdg .opT (br1 .opX .opX (br1 .opZ .opZ hCnot))))))
  have hInv : ∀ (rem₀ acc₀ : List CircuitSym) (i : ℕ),
      (iterFrom (fun p : ℕ × _ => revInvStepFn p.2) (rem₀, acc₀) i).1.length ≤ rem₀.length ∧
      (iterFrom (fun p : ℕ × _ => revInvStepFn p.2) (rem₀, acc₀) i).2.length ≤
        acc₀.length + i * (3 * rem₀.length + 4) := by
    intro rem₀ acc₀ i
    induction i with
    | zero => simp [iterFrom]
    | succ k ih =>
        dsimp only [iterFrom]
        obtain ⟨h1, h2⟩ := revInvStepFn_lengths
          (iterFrom (fun p : ℕ × _ => revInvStepFn p.2) (rem₀, acc₀) k)
        refine ⟨le_trans h1 ih.1, ?_⟩
        have hstepB :
            3 * (iterFrom (fun p : ℕ × _ => revInvStepFn p.2) (rem₀, acc₀) k).1.length + 4 ≤
              3 * rem₀.length + 4 := by
          have := ih.1; omega
        calc
          _ ≤ (acc₀.length + k * (3 * rem₀.length + 4)) + (3 * rem₀.length + 4) :=
              le_trans h2 (Nat.add_le_add ih.2 hstepB)
          _ = acc₀.length + (k + 1) * (3 * rem₀.length + 4) := by ring
  let pState : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X * Polynomial.X + Polynomial.C 6 * Polynomial.X + Polynomial.C 6
  have hBound : ∀ (n : ℕ) (s₀ : List CircuitSym × List CircuitSym) (i : ℕ), i ≤ n →
      (eSt.encode (iterFrom (fun p : ℕ × _ => revInvStepFn p.2) s₀ i)).length ≤
        pState.eval (((pairEnc natEnc eSt).encode (n, s₀)).length) := by
    intro n ⟨rem₀, acc₀⟩ i hi
    obtain ⟨h1, h2⟩ := hInv rem₀ acc₀ i
    let L_in := ((pairEnc natEnc eSt).encode (n, (rem₀, acc₀))).length
    have hL : L_in = n + 2 + (rem₀.length + 2 + acc₀.length) := by
      dsimp [L_in, pairEnc, natEnc, eSt, rawEnc]; simp; omega
    have hi_mul : i * (3 * rem₀.length + 4) ≤ L_in * (3 * L_in + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hlhs : (eSt.encode (iterFrom (fun p : ℕ × _ => revInvStepFn p.2) (rem₀, acc₀) i)).length ≤
        L_in + 2 + (L_in + L_in * (3 * L_in + 4)) := by
      dsimp [eSt, pairEnc, rawEnc]; simp; omega
    have hrhs : pState.eval (((pairEnc natEnc eSt).encode (n, (rem₀, acc₀))).length) =
        3 * L_in * L_in + 6 * L_in + 6 := by
      change pState.eval L_in = _
      dsimp [pState]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    rw [hrhs]
    nlinarith
  let initIn : PolyComp rawEnc (pairEnc natEnc eSt) (fun raw => (raw.length, (raw, []))) :=
    PolyComp.pair rawLenPrim (PolyComp.pair (PolyComp.idComp rawEnc) (PolyComp.const rawEnc rawEnc []))
  ((initIn.seq (PolyComp.forLoop hstep pState hBound)).seq (PolyComp.snd rawEnc rawEnc))

/-- Parameter tuple `(ctrl, (scr, (splitPt, (base₀, gap))))` for `ctrlExpandRaw`. -/
abbrev CtrlParams : Type := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))

def ctrlParamsEnc : TreeEnc CtrlParams :=
  pairEnc natEnc (pairEnc natEnc (pairEnc natEnc (pairEnc natEnc natEnc)))

def affWire (splitPt base₀ gap idx : ℕ) : ℕ :=
  if decide (idx < splitPt) then base₀ + idx else base₀ + gap + idx

def ctrlRawH (ctrl wa : ℕ) : List CircuitSym :=
  rawGate1 .opSdg wa ++ rawGate1 .opH wa ++ rawGate1 .opTdg wa ++
    rawGate2 .opCNOT ctrl wa ++
    rawGate1 .opT wa ++ rawGate1 .opH wa ++ rawGate1 .opS wa

def ctrlRawDiag (op : CircuitSym) (ctrl wa scr : ℕ) : List CircuitSym :=
  rawGate3 .opToffoli ctrl wa scr ++ rawGate1 op scr ++ rawGate3 .opToffoli ctrl wa scr

def ctrlRawToffoli (ctrl wc₁ wc₂ wt scr : ℕ) : List CircuitSym :=
  rawGate3 .opToffoli ctrl wc₁ scr ++ rawGate3 .opToffoli scr wc₂ wt ++
    rawGate3 .opToffoli ctrl wc₁ scr

def ctrlExpandStepFn (st : CtrlParams × (List CircuitSym × List CircuitSym)) :
    CtrlParams × (List CircuitSym × List CircuitSym) :=
  let prm := st.1
  let ctrl := prm.1
  let scr := prm.2.1
  let splitPt := prm.2.2.1
  let base₀ := prm.2.2.2.1
  let gap := prm.2.2.2.2
  let rem := st.2.1
  let acc := st.2.2
  let r1 := rem.tail
  let w1 := affWire splitPt base₀ gap (parseNatFieldFn r1)
  let d1 := dropNatFieldFn r1
  let w2 := affWire splitPt base₀ gap (parseNatFieldFn d1)
  let d2 := dropNatFieldFn d1
  let w3 := affWire splitPt base₀ gap (parseNatFieldFn d2)
  let d3 := dropNatFieldFn d2
  if decide (rem.head? = some .opH) then (prm, (d1, acc ++ ctrlRawH ctrl w1))
  else if decide (rem.head? = some .opS) then (prm, (d1, acc ++ ctrlRawDiag .opS ctrl w1 scr))
  else if decide (rem.head? = some .opSdg) then (prm, (d1, acc ++ ctrlRawDiag .opSdg ctrl w1 scr))
  else if decide (rem.head? = some .opT) then (prm, (d1, acc ++ ctrlRawDiag .opT ctrl w1 scr))
  else if decide (rem.head? = some .opTdg) then (prm, (d1, acc ++ ctrlRawDiag .opTdg ctrl w1 scr))
  else if decide (rem.head? = some .opX) then (prm, (d1, acc ++ rawGate2 .opCNOT ctrl w1))
  else if decide (rem.head? = some .opZ) then (prm, (d1, acc ++ ctrlRawDiag .opZ ctrl w1 scr))
  else if decide (rem.head? = some .opCNOT) then
    (prm, (d2, acc ++ rawGate3 .opToffoli ctrl w1 w2))
  else if decide (rem.head? = some .opToffoli) then
    (prm, (d3, acc ++ ctrlRawToffoli ctrl w1 w2 w3 scr))
  else (prm, ([], acc))

lemma ctrlExpandStepFn_lengths
    (st : CtrlParams × (List CircuitSym × List CircuitSym)) :
    (ctrlExpandStepFn st).1 = st.1 ∧
    (ctrlExpandStepFn st).2.1.length ≤ st.2.1.length ∧
    (ctrlExpandStepFn st).2.2.length ≤
      st.2.2.length + (10 * ((ctrlParamsEnc.encode st.1).length + st.2.1.length) + 15) := by
  rcases st with ⟨⟨ctrl, ⟨scr, ⟨splitPt, ⟨base₀, gap⟩⟩⟩⟩, ⟨rem, acc⟩⟩
  let B := (ctrlParamsEnc.encode (ctrl, (scr, (splitPt, (base₀, gap))))).length + rem.length
  have hprm_len : (ctrlParamsEnc.encode (ctrl, (scr, (splitPt, (base₀, gap))))).length =
      ctrl + scr + splitPt + base₀ + gap + 8 := by
    dsimp [ctrlParamsEnc, pairEnc, natEnc]; simp; omega
  have hr1 : rem.tail.length ≤ rem.length := by cases rem <;> simp
  have hd1 : (dropNatFieldFn rem.tail).length ≤ rem.length :=
    le_trans (dropNatFieldFn_length_le _) hr1
  have hd2 : (dropNatFieldFn (dropNatFieldFn rem.tail)).length ≤ rem.length :=
    le_trans (dropNatFieldFn_length_le _) hd1
  have hd3 : (dropNatFieldFn (dropNatFieldFn (dropNatFieldFn rem.tail))).length ≤ rem.length :=
    le_trans (dropNatFieldFn_length_le _) hd2
  have ha1 : parseNatFieldFn rem.tail ≤ rem.length :=
    le_trans (parseNatFieldFn_le_length _) hr1
  have ha2 : parseNatFieldFn (dropNatFieldFn rem.tail) ≤ rem.length :=
    le_trans (parseNatFieldFn_le_length _) hd1
  have ha3 : parseNatFieldFn (dropNatFieldFn (dropNatFieldFn rem.tail)) ≤ rem.length :=
    le_trans (parseNatFieldFn_le_length _) hd2
  have haff : ∀ idx, idx ≤ rem.length → affWire splitPt base₀ gap idx ≤ B := by
    intro idx hidx
    unfold affWire
    split_ifs <;> dsimp [B] <;> omega
  have hw1 := haff _ ha1
  have hw2 := haff _ ha2
  have hw3 := haff _ ha3
  have hctrlB : ctrl ≤ B := by dsimp [B]; omega
  have hscrB : scr ≤ B := by dsimp [B]; omega
  dsimp only [ctrlExpandStepFn]
  change _ ∧ _ ∧ _ ≤ acc.length + (10 * B + 15)
  repeat' split_ifs
  all_goals
    refine ⟨rfl, ?_, ?_⟩
    all_goals
      simp only [ctrlRawH, ctrlRawDiag, ctrlRawToffoli, List.length_append, List.length_nil,
        rawGate1_length, rawGate2_length, rawGate3_length]
      omega

private lemma ctrlExpandStepFn_gate {K N : ℕ}
    (ctrl scr : Fin N) (hcs : ctrl ≠ scr)
    (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (splitPt base₀ gap : ℕ)
    (hwires : ∀ i : Fin K, (wires i).val = affWire splitPt base₀ gap i.val)
    (g : UnivGate K) (rest acc : List CircuitSym) :
    let prm : CtrlParams := (ctrl.val, (scr.val, (splitPt, (base₀, gap))))
    ctrlExpandStepFn (prm, (encodeUnivGate g ++ rest, acc)) =
      (prm, (rest, acc ++ (ctrlUnivGate ctrl scr hcs wires hctrl hscr g).flatMap encodeUnivGate)) := by
  intro prm
  dsimp only [prm]
  cases g <;>
    simp only [ctrlExpandStepFn, ctrlUnivGate, ctrlRawH, ctrlRawDiag, ctrlRawToffoli,
      encodeUnivGate, rawGate1, rawGate2, rawGate3, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.append_assoc, List.head?_cons, List.tail_cons,
      Option.some.injEq, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      parseNatFieldFn_encodeNatField, dropNatFieldFn_encodeNatField, hwires]

def ctrlExpandRawFn (inp : CtrlParams × List CircuitSym) : List CircuitSym :=
  (_root_.TruthMines.PerfectCompletenessQPCP.forLoop
    (fun p : ℕ × (CtrlParams × (List CircuitSym × List CircuitSym)) => ctrlExpandStepFn p.2)
    (inp.2.length, (inp.1, (inp.2, [])))).2.2

theorem ctrlExpandRawFn_spec {K N : ℕ}
    (ctrl scr : Fin N) (hcs : ctrl ≠ scr)
    (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (splitPt base₀ gap : ℕ)
    (hwires : ∀ i : Fin K, (wires i).val = affWire splitPt base₀ gap i.val)
    (C : List (UnivGate K)) :
    ctrlExpandRawFn ((ctrl.val, (scr.val, (splitPt, (base₀, gap)))), C.flatMap encodeUnivGate) =
      (ctrlUnivCircuit ctrl scr hcs wires hctrl hscr C).flatMap encodeUnivGate := by
  let prm : CtrlParams := (ctrl.val, (scr.val, (splitPt, (base₀, gap))))
  suffices hgen : ∀ (D : List (UnivGate K)) (k : ℕ) (acc : List CircuitSym),
      D.length ≤ k →
      iterFrom
        (fun p : ℕ × (CtrlParams × (List CircuitSym × List CircuitSym)) => ctrlExpandStepFn p.2)
        (prm, (D.flatMap encodeUnivGate, acc)) k =
      (prm, ([], acc ++ (ctrlUnivCircuit ctrl scr hcs wires hctrl hscr D).flatMap encodeUnivGate)) by
    unfold ctrlExpandRawFn
    rw [forLoop_eq_iterFrom, hgen C _ [] (length_le_flatMap_encodeUnivGate C), List.nil_append]
  intro D
  induction D with
  | nil =>
      intro k acc _
      induction k with
      | zero => simp [iterFrom, ctrlUnivCircuit]
      | succ j ih =>
          rw [iterFrom_const_succ]
          exact ih (Nat.zero_le _)
  | cons g rest ih =>
      intro k acc hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
      rw [iterFrom_const_succ, List.flatMap_cons,
        ctrlExpandStepFn_gate ctrl scr hcs wires hctrl hscr splitPt base₀ gap hwires g _ acc,
        ih k' _ (by simp at hk; omega)]
      simp only [ctrlUnivCircuit, List.flatMap_cons, List.flatMap_append, List.append_assoc]

noncomputable def ctrlExpandRaw :
    PolyComp (pairEnc ctrlParamsEnc rawEnc) rawEnc ctrlExpandRawFn :=
  let eInner := pairEnc rawEnc rawEnc
  let eSt := pairEnc ctrlParamsEnc eInner
  let pSt := PolyComp.snd natEnc eSt
  let pPrm := pSt.seq (PolyComp.fst ctrlParamsEnc eInner)
  let pCtrl := pPrm.seq (PolyComp.fst natEnc _)
  let pP1 := pPrm.seq (PolyComp.snd natEnc _)
  let pScr := pP1.seq (PolyComp.fst natEnc _)
  let pP2 := pP1.seq (PolyComp.snd natEnc _)
  let pSplit := pP2.seq (PolyComp.fst natEnc _)
  let pP3 := pP2.seq (PolyComp.snd natEnc _)
  let pBase := pP3.seq (PolyComp.fst natEnc natEnc)
  let pGap := pP3.seq (PolyComp.snd natEnc natEnc)
  let pRem := (pSt.seq (PolyComp.snd ctrlParamsEnc eInner)).seq (PolyComp.fst rawEnc rawEnc)
  let pAcc := (pSt.seq (PolyComp.snd ctrlParamsEnc eInner)).seq (PolyComp.snd rawEnc rawEnc)
  let mkAff {α : Type} {ea : TreeEnc α} {sp b₀ gp idx : α → ℕ}
      (hsp : PolyComp ea natEnc sp) (hb₀ : PolyComp ea natEnc b₀)
      (hgp : PolyComp ea natEnc gp) (hidx : PolyComp ea natEnc idx) :
      PolyComp ea natEnc (fun a => affWire (sp a) (b₀ a) (gp a) (idx a)) :=
    PolyComp.ite ((PolyComp.pair hidx hsp).seq natLt)
      (PolyComp.add hb₀ hidx) (PolyComp.add (PolyComp.add hb₀ hgp) hidx)
  let pR1 := pRem.seq rawTail
  let pW1 := mkAff pSplit pBase pGap (pR1.seq parseNatField)
  let pD1 := pR1.seq dropNatField
  let pW2 := mkAff pSplit pBase pGap (pD1.seq parseNatField)
  let pD2 := pD1.seq dropNatField
  let pW3 := mkAff pSplit pBase pGap (pD2.seq parseNatField)
  let pD3 := pD2.seq dropNatField
  let pEmitH : PolyComp (pairEnc natEnc eSt) rawEnc (fun p =>
      ctrlRawH p.2.1.1 (affWire p.2.1.2.2.1 p.2.1.2.2.2.1 p.2.1.2.2.2.2
        (parseNatFieldFn p.2.2.1.tail))) :=
    PolyComp.appendRaw
      (PolyComp.appendRaw
        (PolyComp.appendRaw
          (PolyComp.appendRaw
            (PolyComp.appendRaw
              (PolyComp.appendRaw (PolyComp.gate1 .opSdg pW1) (PolyComp.gate1 .opH pW1))
              (PolyComp.gate1 .opTdg pW1))
            (PolyComp.gate2 .opCNOT pCtrl pW1))
          (PolyComp.gate1 .opT pW1))
        (PolyComp.gate1 .opH pW1))
      (PolyComp.gate1 .opS pW1)
  let mkEmitDiag (op : CircuitSym) : PolyComp (pairEnc natEnc eSt) rawEnc (fun p =>
      ctrlRawDiag op p.2.1.1
        (affWire p.2.1.2.2.1 p.2.1.2.2.2.1 p.2.1.2.2.2.2 (parseNatFieldFn p.2.2.1.tail))
        p.2.1.2.1) :=
    PolyComp.appendRaw
      (PolyComp.appendRaw
        (PolyComp.gate3 .opToffoli pCtrl pW1 pScr)
        (PolyComp.gate1 op pScr))
      (PolyComp.gate3 .opToffoli pCtrl pW1 pScr)
  let pEmitTof : PolyComp (pairEnc natEnc eSt) rawEnc (fun p =>
      ctrlRawToffoli p.2.1.1
        (affWire p.2.1.2.2.1 p.2.1.2.2.2.1 p.2.1.2.2.2.2 (parseNatFieldFn p.2.2.1.tail))
        (affWire p.2.1.2.2.1 p.2.1.2.2.2.1 p.2.1.2.2.2.2
          (parseNatFieldFn (dropNatFieldFn p.2.2.1.tail)))
        (affWire p.2.1.2.2.1 p.2.1.2.2.2.1 p.2.1.2.2.2.2
          (parseNatFieldFn (dropNatFieldFn (dropNatFieldFn p.2.2.1.tail))))
        p.2.1.2.1) :=
    PolyComp.appendRaw
      (PolyComp.appendRaw
        (PolyComp.gate3 .opToffoli pCtrl pW1 pScr)
        (PolyComp.gate3 .opToffoli pScr pW2 pW3))
      (PolyComp.gate3 .opToffoli pCtrl pW1 pScr)
  let mkOut {fRem fEmit : (ℕ × (CtrlParams × (List CircuitSym × List CircuitSym))) → List CircuitSym}
      (hRem : PolyComp (pairEnc natEnc eSt) rawEnc fRem)
      (hEmit : PolyComp (pairEnc natEnc eSt) rawEnc fEmit) :=
    PolyComp.pair pPrm (PolyComp.pair hRem (PolyComp.appendRaw pAcc hEmit))
  let hBase : PolyComp (pairEnc natEnc eSt) eSt (fun p => (p.2.1, ([], p.2.2.2))) :=
    PolyComp.pair pPrm (PolyComp.pair (PolyComp.const _ rawEnc []) pAcc)
  let hTof := PolyComp.ite (pRem.seq (rawHeadEq .opToffoli)) (mkOut pD3 pEmitTof) hBase
  let hCnot := PolyComp.ite (pRem.seq (rawHeadEq .opCNOT))
    (mkOut pD2 (PolyComp.gate3 .opToffoli pCtrl pW1 pW2)) hTof
  let hZ := PolyComp.ite (pRem.seq (rawHeadEq .opZ)) (mkOut pD1 (mkEmitDiag .opZ)) hCnot
  let hX := PolyComp.ite (pRem.seq (rawHeadEq .opX))
    (mkOut pD1 (PolyComp.gate2 .opCNOT pCtrl pW1)) hZ
  let hTdg := PolyComp.ite (pRem.seq (rawHeadEq .opTdg)) (mkOut pD1 (mkEmitDiag .opTdg)) hX
  let hT := PolyComp.ite (pRem.seq (rawHeadEq .opT)) (mkOut pD1 (mkEmitDiag .opT)) hTdg
  let hSdg := PolyComp.ite (pRem.seq (rawHeadEq .opSdg)) (mkOut pD1 (mkEmitDiag .opSdg)) hT
  let hS := PolyComp.ite (pRem.seq (rawHeadEq .opS)) (mkOut pD1 (mkEmitDiag .opS)) hSdg
  let hstep : PolyComp (pairEnc natEnc eSt) eSt (fun p => ctrlExpandStepFn p.2) :=
    PolyComp.ite (pRem.seq (rawHeadEq .opH)) (mkOut pD1 pEmitH) hS
  have hInv : ∀ (prm₀ : CtrlParams) (rem₀ acc₀ : List CircuitSym) (i : ℕ),
      (iterFrom (fun p : ℕ × _ => ctrlExpandStepFn p.2) (prm₀, (rem₀, acc₀)) i).1 = prm₀ ∧
      (iterFrom (fun p : ℕ × _ => ctrlExpandStepFn p.2) (prm₀, (rem₀, acc₀)) i).2.1.length ≤
        rem₀.length ∧
      (iterFrom (fun p : ℕ × _ => ctrlExpandStepFn p.2) (prm₀, (rem₀, acc₀)) i).2.2.length ≤
        acc₀.length + i * (10 * ((ctrlParamsEnc.encode prm₀).length + rem₀.length) + 15) := by
    intro prm₀ rem₀ acc₀ i
    induction i with
    | zero => simp [iterFrom]
    | succ k ih =>
        dsimp only [iterFrom]
        obtain ⟨hp, hr, ha⟩ := ctrlExpandStepFn_lengths
          (iterFrom (fun p : ℕ × _ => ctrlExpandStepFn p.2) (prm₀, (rem₀, acc₀)) k)
        rw [ih.1] at hp ha
        refine ⟨hp, le_trans hr ih.2.1, ?_⟩
        have hstepB :
            10 * ((ctrlParamsEnc.encode prm₀).length +
              (iterFrom (fun p : ℕ × _ => ctrlExpandStepFn p.2) (prm₀, (rem₀, acc₀)) k).2.1.length) +
              15 ≤
            10 * ((ctrlParamsEnc.encode prm₀).length + rem₀.length) + 15 := by
          have := ih.2.1; omega
        calc
          _ ≤ (acc₀.length + k * (10 * ((ctrlParamsEnc.encode prm₀).length + rem₀.length) + 15)) +
                (10 * ((ctrlParamsEnc.encode prm₀).length + rem₀.length) + 15) :=
              le_trans ha (Nat.add_le_add ih.2.2 hstepB)
          _ = acc₀.length +
                (k + 1) * (10 * ((ctrlParamsEnc.encode prm₀).length + rem₀.length) + 15) := by ring
  let pState : Polynomial ℕ :=
    Polynomial.C 10 * Polynomial.X * Polynomial.X + Polynomial.C 18 * Polynomial.X + Polynomial.C 8
  have hBound : ∀ (n : ℕ) (s₀ : CtrlParams × (List CircuitSym × List CircuitSym)) (i : ℕ),
      i ≤ n →
      (eSt.encode (iterFrom (fun p : ℕ × _ => ctrlExpandStepFn p.2) s₀ i)).length ≤
        pState.eval (((pairEnc natEnc eSt).encode (n, s₀)).length) := by
    intro n ⟨prm₀, ⟨rem₀, acc₀⟩⟩ i hi
    obtain ⟨hp, hr, ha⟩ := hInv prm₀ rem₀ acc₀ i
    let L_in := ((pairEnc natEnc eSt).encode (n, (prm₀, (rem₀, acc₀)))).length
    have hL : L_in = n + 2 + ((ctrlParamsEnc.encode prm₀).length + 2 + (rem₀.length + 2 + acc₀.length)) := by
      dsimp [L_in, pairEnc, natEnc, eSt, eInner, rawEnc]; simp; omega
    have hi_mul : i * (10 * ((ctrlParamsEnc.encode prm₀).length + rem₀.length) + 15) ≤
        L_in * (10 * L_in + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hlhs :
        (eSt.encode (iterFrom (fun p : ℕ × _ => ctrlExpandStepFn p.2)
          (prm₀, (rem₀, acc₀)) i)).length ≤
        L_in + 2 + (L_in + 2 + (L_in + L_in * (10 * L_in + 15))) := by
      dsimp [eSt, eInner, pairEnc, rawEnc]
      rw [hp]; simp; omega
    have hrhs : pState.eval (((pairEnc natEnc eSt).encode (n, (prm₀, (rem₀, acc₀)))).length) =
        10 * L_in * L_in + 18 * L_in + 8 := by
      change pState.eval L_in = _
      dsimp [pState]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    rw [hrhs]
    nlinarith
  let pInPrm := PolyComp.fst ctrlParamsEnc rawEnc
  let pInRaw := PolyComp.snd ctrlParamsEnc rawEnc
  let initIn : PolyComp (pairEnc ctrlParamsEnc rawEnc) (pairEnc natEnc eSt)
      (fun inp => (inp.2.length, (inp.1, (inp.2, [])))) :=
    PolyComp.pair (pInRaw.seq rawLenPrim)
      (PolyComp.pair pInPrm (PolyComp.pair pInRaw (PolyComp.const _ rawEnc [])))
  (((initIn.seq (PolyComp.forLoop hstep pState hBound)).seq
    (PolyComp.snd ctrlParamsEnc eInner)).seq (PolyComp.snd rawEnc rawEnc))

end TruthMines.PerfectCompletenessQPCP
end
