module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedRelabel

/-! A fixed compound-expression program is lowered to the already verified
bounded register machine. The logical execution relation is only a
proof interface: every step, test and update has a concrete program. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured RegisterBinary
open BoundedLanguage

inductive Stmt (S A : Type)
  | skip
  | primitive (p : BoundedLanguage.Cmd S A)
  | set (x : S) (e : Expr S A)
  | put (a : A) (i e : Expr S A)
  | clear (a : A)
  | seq (u v : Stmt S A)
  | ifNonzero (x : S) (u v : Stmt S A)
  | whileNonzero (x : S) (u : Stmt S A)

variable {S A R : Type}

def Stmt.slots : Stmt S A→ℕ
  | .skip | .clear _ | .primitive _ => 0
  | .set _ e => e.slots
  | .put _ i e => i.slots+e.slots
  | .seq u v | .ifNonzero _ u v => max u.slots v.slots
  | .whileNonzero _ u => u.slots

def prefixRoles {m n : ℕ} (h : m≤n) (r : Fin n ↪ R) : Fin m ↪ R :=
  (offsetEmb 0 (by simpa using h)).trans r

def suffixRoles {m n : ℕ} (r : Fin (m+n) ↪ R) : Fin n ↪ R :=
  (offsetEmb m (by omega)).trans r

theorem suffix_ne {m n : ℕ} (r : Fin (m+n) ↪ R) (i : Fin n) (j : Fin m) :
    suffixRoles r i≠prefixRoles (Nat.le_add_right m n) r j := by
  intro he
  have h := congrArg Fin.val (r.injective he)
  change m+i.val=0+j.val at h
  have := j.isLt
  omega

def Stmt.compile (b : S ↪ R) : (p : Stmt S A)→(r : Fin p.slots ↪ R)→
    (∀ i y,r i≠b y)→BoundedLanguage.Cmd R A
  | .skip,_,_ => .skip
  | .primitive p,_,_ => p.relabel b
  | .set x e,r,h => writeScalar b x e r h
  | .put a i e,r,h =>
    writeCell b a i e (prefixRoles (Nat.le_add_right i.slots e.slots) r) (suffixRoles r)
      (fun _ y => h _ y) (fun _ y => h _ y) (suffix_ne r)
  | .clear a,_,_ => .clearArray a
  | .seq u v,r,h => .seq
    (u.compile b (prefixRoles (le_max_left _ _) r) (fun _ y => h _ y))
    (v.compile b (prefixRoles (le_max_right _ _) r) (fun _ y => h _ y))
  | .ifNonzero x u v,r,h => .ifNonzero (b x)
    (u.compile b (prefixRoles (le_max_left _ _) r) (fun _ y => h _ y))
    (v.compile b (prefixRoles (le_max_right _ _) r) (fun _ y => h _ y))
  | .whileNonzero x u,r,h => .whileNonzero (b x) (u.compile b r h)

variable [DecidableEq S] [DecidableEq A]

/-- Direct logical specification with all arithmetic and array indices
bounded. The index counts the exact lowered high-level steps. -/
inductive Run (B : ℕ) : Stmt S A→Registers S A→Registers S A→ℕ→Prop
  | skip (M) : Run B .skip M M 1
  | primitive {p M N t} (h : BoundedLanguage.Exec B p M N t) (hN : Bounded B N) :
      Run B (.primitive p) M N t
  | set (M) (x) (e : Expr S A) (hg : e.Good B M) :
      Run B (.set x e) M (M.setScalar x (e.eval M)) (e.slots+1)
  | put (M) (a) (i e : Expr S A) (hi : i.Good B M) (he : e.Good B M)
      (ha : i.eval M<(M.array a).length) :
      Run B (.put a i e) M (M.setArray a ((M.array a).set (i.eval M) (e.eval M))) (i.slots+(e.slots+1))
  | clear (M) (a) : Run B (.clear a) M (M.setArray a []) 1
  | seq {u v M N O t w} (hu : Run B u M N t) (hv : Run B v N O w) : Run B (.seq u v) M O (t+w)
  | ifTrue {x u v M N t} (hx : 0<M.scalar x) (hu : Run B u M N t) :
      Run B (.ifNonzero x u v) M N (1+t)
  | ifFalse {x u v M N t} (hx : M.scalar x=0) (hv : Run B v M N t) :
      Run B (.ifNonzero x u v) M N (1+t)
  | whileFalse {x u M} (hx : M.scalar x=0) : Run B (.whileNonzero x u) M M 1
  | whileTrue {x u M N O t w} (hx : 0<M.scalar x) (hu : Run B u M N t)
      (hw : Run B (.whileNonzero x u) N O w) : Run B (.whileNonzero x u) M O (1+t+w)

theorem Run.bounded {B : ℕ} {p : Stmt S A} {M N : Registers S A} {t : ℕ}
    (h : Run B p M N t) (hM : Bounded B M) : Bounded B N := by
  induction h with
  | skip => exact hM
  | primitive _ hN => exact hN
  | set M x e hg => exact hM.setScalar x _ (Expr.good_bound hg)
  | put M a i e hi he ha => exact hM.setCell a _ _ (Expr.good_bound he)
  | clear M a => exact hM.setArray a [] (by simp) (by simp)
  | seq hu hv ihu ihv => exact ihv (ihu hM)
  | ifTrue hx hu ih => exact ih hM
  | ifFalse hx hv ih => exact ih hM
  | whileFalse => exact hM
  | whileTrue hx hu hw ihu ihw => exact ihw (ihu hM)

variable [DecidableEq R]

/-- Exact realization of every bounded compound-expression execution. -/
theorem Run.compile_correct {B : ℕ} {p : Stmt S A} {M N : Registers S A} {t : ℕ}
    (h : Run B p M N t) (b : S ↪ R) (r : Fin p.slots ↪ R)
    (hd : ∀ i y,r i≠b y) (P : Registers R A) (hp : Bounded B P) (hv : viewState b P=M) :
    ∃ Q,BoundedLanguage.Exec B (p.compile b r hd) P Q t ∧ Bounded B Q ∧ viewState b Q=N := by
  induction h generalizing P with
  | skip M => exact ⟨P,BoundedLanguage.Exec.skip P,hp,hv⟩
  | @primitive p M N t h hN =>
    obtain ⟨Q,hQ,hQv,hQf⟩ := h.relabel_correct b P hv (fun x _ => hp.scalar x)
    exact ⟨Q,hQ,relabel_bounded b N Q B hQv hN (relabel_extra_bound hQf (fun x _ => hp.scalar x)),hQv⟩
  | set M x e hg =>
    obtain ⟨Q,hQ,hQb,hQv⟩ := writeScalar_exec b x e r hd B P hp (by rw [hv]; exact hg)
    exact ⟨Q,hQ,hQb,by rw [hQv,hv]⟩
  | put M a i e hi he ha =>
    have hpa : i.eval (viewState b P)<(P.array a).length := by
      change i.eval (viewState b P)<((viewState b P).array a).length
      rwa [hv]
    obtain ⟨Q,hQ,hQb,hQv⟩ := writeCell_exec b a i e
      (prefixRoles (Nat.le_add_right i.slots e.slots) r) (suffixRoles r)
      (fun _ y => hd _ y) (fun _ y => hd _ y) (suffix_ne r) B P hp
      (by rw [hv]; exact hi) (by rw [hv]; exact he) hpa
    have ha' : P.array a=M.array a := congrFun (congrArg Registers.array hv) a
    exact ⟨Q,hQ,hQb,by rw [hQv,hv,ha']⟩
  | clear M a =>
    exact ⟨P.setArray a [],BoundedLanguage.Exec.clearArray P a hp,hp.setArray a [] (by simp) (by simp),
      by rw [viewState_setArray,hv]⟩
  | @seq u v M N O t w hu hw ihu ihw =>
    obtain ⟨Q,hQ,hQb,hQv⟩ := ihu (prefixRoles (le_max_left _ _) r) (fun _ y => hd _ y) P hp hv
    obtain ⟨Z,hZ,hZb,hZv⟩ := ihw (prefixRoles (le_max_right _ _) r) (fun _ y => hd _ y) Q hQb hQv
    exact ⟨Z,BoundedLanguage.Exec.seq hQ hZ,hZb,hZv⟩
  | @ifTrue x u v M N t hx hu ihu =>
    obtain ⟨Q,hQ,hQb,hQv⟩ := ihu (prefixRoles (le_max_left _ _) r) (fun _ y => hd _ y) P hp hv
    have hr : 0<P.scalar (b x) := by change 0<(viewState b P).scalar x; rwa [hv]
    exact ⟨Q,BoundedLanguage.Exec.ifTrue hr hQ,hQb,hQv⟩
  | @ifFalse x u v M N t hx hw ihw =>
    obtain ⟨Q,hQ,hQb,hQv⟩ := ihw (prefixRoles (le_max_right _ _) r) (fun _ y => hd _ y) P hp hv
    have hr : P.scalar (b x)=0 := by change (viewState b P).scalar x=0; rwa [hv]
    exact ⟨Q,BoundedLanguage.Exec.ifFalse hr hQ,hQb,hQv⟩
  | @whileFalse x u M hx =>
    have hr : P.scalar (b x)=0 := by change (viewState b P).scalar x=0; rwa [hv]
    exact ⟨P,BoundedLanguage.Exec.whileFalse hr,hp,hv⟩
  | @whileTrue x u M N O t w hx hu hw ihu ihw =>
    obtain ⟨Q,hQ,hQb,hQv⟩ := ihu r hd P hp hv
    obtain ⟨Z,hZ,hZb,hZv⟩ := ihw r hd Q hQb hQv
    have hr : 0<P.scalar (b x) := by change 0<(viewState b P).scalar x; rwa [hv]
    exact ⟨Z,BoundedLanguage.Exec.whileTrue hr hQ hZ,hZb,hZv⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
