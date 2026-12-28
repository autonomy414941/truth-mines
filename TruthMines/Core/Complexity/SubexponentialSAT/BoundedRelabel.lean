module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionWrites

/-! Relabel ordinary bounded instructions within a larger register
file without changing the execution or touching unselected registers.
Compound expressions and primitive loops can therefore share one
logical register machine and one fixed set of compiler temporaries. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

open FiniteStackTM2.Structured RegisterBinary Expression

variable {S A R : Type}

def Cmd.relabel (e : S ↪ R) : Cmd S A→Cmd R A
  | .skip => .skip
  | .assign op dst x y => .assign op (e dst) (e x) (e y)
  | .const dst n => .const (e dst) n
  | .copy src dst h => .copy (e src) (e dst) (fun he => h (e.injective he))
  | .get a idx dst h => .get a (e idx) (e dst) (fun he => h (e.injective he))
  | .put a idx src h => .put a (e idx) (e src) (fun he => h (e.injective he))
  | .cons a src => .cons a (e src)
  | .tail a => .tail a
  | .clearArray a => .clearArray a
  | .seq p q => .seq (p.relabel e) (q.relabel e)
  | .ifNonzero r p q => .ifNonzero (e r) (p.relabel e) (q.relabel e)
  | .whileNonzero r p => .whileNonzero (e r) (p.relabel e)

theorem Cmd.relabel_writesScalar (e : S ↪ R) (p : Cmd S A) (x : S) (h : ¬p.writesScalar x) :
    ¬(p.relabel e).writesScalar (e x) := by
  induction p <;> simp_all [Cmd.relabel,Cmd.writesScalar,e.injective.eq_iff]

theorem Cmd.relabel_writesArray (e : S ↪ R) (p : Cmd S A) (a : A) (h : ¬p.writesArray a) :
    ¬(p.relabel e).writesArray a := by
  induction p <;> simp_all [Cmd.relabel,Cmd.writesArray]

variable [DecidableEq S] [DecidableEq R] [DecidableEq A]

def ExtraFrame (e : S ↪ R) (P Q : Registers R A) : Prop :=
  ∀ r : R,(∀ s,e s≠r)→Q.scalar r=P.scalar r

omit [DecidableEq S] [DecidableEq R] [DecidableEq A] in
theorem ExtraFrame.trans {e : S ↪ R} {P Q Z : Registers R A}
    (h : ExtraFrame e P Q) (h' : ExtraFrame e Q Z) : ExtraFrame e P Z :=
  fun r hr => (h' r hr).trans (h r hr)

omit [DecidableEq S] [DecidableEq R] [DecidableEq A] in
theorem relabel_bounded (e : S ↪ R) (M : Registers S A) (P : Registers R A) (B : ℕ)
    (hv : viewState e P=M) (hM : Bounded B M) (hExtra : ∀ r,(∀ s,e s≠r)→P.scalar r≤B) :
    Bounded B P := by
  refine ⟨?_,?_,?_⟩
  · intro r
    by_cases he : ∃ s,e s=r
    · obtain ⟨s,rfl⟩ := he
      change (viewState e P).scalar s≤B
      rw [hv]; exact hM.scalar s
    · exact hExtra _ (fun s hs => he ⟨s,hs⟩)
  · intro a
    change ((viewState e P).array a).length≤B
    rw [hv]; exact hM.length a
  · intro a n hn
    have hn' : n∈(viewState e P).array a := hn
    rw [hv] at hn'
    exact hM.cell a n hn'

omit [DecidableEq S] [DecidableEq A] in
theorem setScalar_extra (e : S ↪ R) (P : Registers R A) (s : S) (n : ℕ) :
    ExtraFrame e P (P.setScalar (e s) n) :=
  fun _ hr => Registers.scalar_set_ne P (Ne.symm (hr s)) _

omit [DecidableEq S] [DecidableEq R] [DecidableEq A] in
theorem relabel_extra_bound {e : S ↪ R} {P Q : Registers R A} {B : ℕ}
    (h : ExtraFrame e P Q) (hB : ∀ r,(∀ s,e s≠r)→P.scalar r≤B) :
    ∀ r,(∀ s,e s≠r)→Q.scalar r≤B := by
  intro r hr
  rw [h r hr]
  exact hB r hr

theorem Exec.relabel_correct {B : ℕ} {p : Cmd S A} {M N : Registers S A} {t : ℕ}
    (h : Exec B p M N t) (e : S ↪ R) (P : Registers R A)
    (hv : viewState e P=M) (hExtra : ∀ r,(∀ s,e s≠r)→P.scalar r≤B) :
    ∃ Q,Exec B (p.relabel e) P Q t ∧ viewState e Q=N ∧ ExtraFrame e P Q := by
  induction h generalizing P with
  | skip M => exact ⟨P,.skip P,hv,fun _ _ => rfl⟩
  | assign M op dst x y hM =>
    have hP := relabel_bounded e M P B hv hM hExtra
    have hx : P.scalar (e x)=M.scalar x := congrFun (congrArg Registers.scalar hv) x
    have hy : P.scalar (e y)=M.scalar y := congrFun (congrArg Registers.scalar hv) y
    let Q := P.setScalar (e dst) (op.eval (M.scalar x) (M.scalar y))
    refine ⟨Q,?_,?_,setScalar_extra _ _ _ _⟩
    · simpa only [Cmd.relabel,Q,← hx,← hy] using Exec.assign P op (e dst) (e x) (e y) hP
    · simp only [Q,viewState_setScalar,hv]
  | const M dst n hM hn =>
    exact ⟨P.setScalar (e dst) n,.const P (e dst) n (relabel_bounded e M P B hv hM hExtra) hn,
      by rw [viewState_setScalar,hv],setScalar_extra _ _ _ _⟩
  | copy M src dst hd hM =>
    have hP := relabel_bounded e M P B hv hM hExtra
    have hs : P.scalar (e src)=M.scalar src := congrFun (congrArg Registers.scalar hv) src
    let Q := P.setScalar (e dst) (M.scalar src)
    exact ⟨Q,by simpa only [Cmd.relabel,Q,hs] using Exec.copy P (e src) (e dst) (fun h => hd (e.injective h)) hP,
      by simp only [Q,viewState_setScalar,hv],setScalar_extra _ _ _ _⟩
  | get M a idx dst hd hM hi =>
    have hP := relabel_bounded e M P B hv hM hExtra
    have hs : P.scalar (e idx)=M.scalar idx := congrFun (congrArg Registers.scalar hv) idx
    have ha : P.array a=M.array a := congrFun (congrArg Registers.array hv) a
    have hi' : P.scalar (e idx)<(P.array a).length := by rwa [hs,ha]
    let Q := P.setScalar (e dst) ((M.array a)[M.scalar idx]'hi)
    refine ⟨Q,?_,by simp only [Q,viewState_setScalar,hv],setScalar_extra _ _ _ _⟩
    simpa only [Cmd.relabel,Q,hs,ha] using Exec.get P a (e idx) (e dst) (fun h => hd (e.injective h)) hP hi'
  | put M a idx src hd hM hi =>
    have hP := relabel_bounded e M P B hv hM hExtra
    have hs : P.scalar (e idx)=M.scalar idx := congrFun (congrArg Registers.scalar hv) idx
    have hsrc : P.scalar (e src)=M.scalar src := congrFun (congrArg Registers.scalar hv) src
    have ha : P.array a=M.array a := congrFun (congrArg Registers.array hv) a
    have hi' : P.scalar (e idx)<(P.array a).length := by rwa [hs,ha]
    let Q := P.setArray a ((M.array a).set (M.scalar idx) (M.scalar src))
    refine ⟨Q,?_,by simp only [Q,viewState_setArray,hv],fun _ _ => rfl⟩
    simpa only [Cmd.relabel,Q,hs,ha,hsrc] using Exec.put P a (e idx) (e src) (fun h => hd (e.injective h)) hP hi'
  | cons M a src hM =>
    have hP := relabel_bounded e M P B hv hM hExtra
    have hs : P.scalar (e src)=M.scalar src := congrFun (congrArg Registers.scalar hv) src
    have ha : P.array a=M.array a := congrFun (congrArg Registers.array hv) a
    let Q := P.setArray a (M.scalar src::M.array a)
    exact ⟨Q,by simpa only [Cmd.relabel,Q,hs,ha] using Exec.cons P a (e src) hP,
      by simp only [Q,viewState_setArray,hv],fun _ _ => rfl⟩
  | tail M a v vs hM he =>
    have hP := relabel_bounded e M P B hv hM hExtra
    have ha : P.array a=M.array a := congrFun (congrArg Registers.array hv) a
    exact ⟨P.setArray a vs,Exec.tail P a v vs hP (ha.trans he),by rw [viewState_setArray,hv],fun _ _ => rfl⟩
  | clearArray M a hM =>
    exact ⟨P.setArray a [],Exec.clearArray P a (relabel_bounded e M P B hv hM hExtra),
      by rw [viewState_setArray,hv],fun _ _ => rfl⟩
  | seq hp hq ihp ihq =>
    obtain ⟨Q,hQ,hQv,hQf⟩ := ihp P hv hExtra
    obtain ⟨Z,hZ,hZv,hZf⟩ := ihq Q hQv (relabel_extra_bound hQf hExtra)
    exact ⟨Z,.seq hQ hZ,hZv,hQf.trans hZf⟩
  | ifTrue hr hp ih =>
    obtain ⟨Q,hQ,hQv,hQf⟩ := ih P hv hExtra
    exact ⟨Q,.ifTrue (by change 0<(viewState e P).scalar _; rwa [hv]) hQ,hQv,hQf⟩
  | ifFalse hr hq ih =>
    obtain ⟨Q,hQ,hQv,hQf⟩ := ih P hv hExtra
    exact ⟨Q,.ifFalse (by change (viewState e P).scalar _=0; rwa [hv]) hQ,hQv,hQf⟩
  | whileFalse hr =>
    exact ⟨P,.whileFalse (by change (viewState e P).scalar _=0; rwa [hv]),hv,fun _ _ => rfl⟩
  | whileTrue hr hp hw ihp ihw =>
    obtain ⟨Q,hQ,hQv,hQf⟩ := ihp P hv hExtra
    obtain ⟨Z,hZ,hZv,hZf⟩ := ihw Q hQv (relabel_extra_bound hQf hExtra)
    exact ⟨Z,.whileTrue (by change 0<(viewState e P).scalar _; rwa [hv]) hQ hZ,hZv,hQf.trans hZf⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
