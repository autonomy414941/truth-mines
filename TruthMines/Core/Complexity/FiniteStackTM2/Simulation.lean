module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Tactic.Ring

/-! # Finite TM2 configurations, time-controlled submachine embedding and output-length bounds

This is the original machine construction used by the gate compiler, on Mathlib's
`Turing.FinTM2` and `Turing.TM2ComputableInPolyTime`. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2

open scoped BigOperators
open Turing StateTransition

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

end TruthMines.Core.Complexity.FiniteStackTM2
end
