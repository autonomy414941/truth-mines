module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedRelabel

/-! Embedding bounded register programs into a larger array file.
Unselected arrays are preserved throughout execution. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

open FiniteStackTM2.Structured RegisterBinary Expression

variable {S A D : Type}

def Cmd.relabelArray (e : A ↪ D) : Cmd S A → Cmd S D
  | .skip => .skip
  | .assign op dst x y => .assign op dst x y
  | .const dst n => .const dst n
  | .copy src dst h => .copy src dst h
  | .get a i dst h => .get (e a) i dst h
  | .put a i src h => .put (e a) i src h
  | .cons a src => .cons (e a) src
  | .tail a => .tail (e a)
  | .clearArray a => .clearArray (e a)
  | .seq p q => .seq (p.relabelArray e) (q.relabelArray e)
  | .ifNonzero r p q => .ifNonzero r (p.relabelArray e) (q.relabelArray e)
  | .whileNonzero r p => .whileNonzero r (p.relabelArray e)

def arrayView (e : A ↪ D) (P : Registers S D) : Registers S A :=
  ⟨P.scalar, fun a => P.array (e a)⟩

def ExtraArrayFrame (e : A ↪ D) (P Q : Registers S D) : Prop :=
  ∀ d, (∀ a,e a ≠ d) → Q.array d = P.array d

theorem ExtraArrayFrame.trans {e : A ↪ D} {P Q Z : Registers S D}
    (h : ExtraArrayFrame e P Q) (h' : ExtraArrayFrame e Q Z) : ExtraArrayFrame e P Z :=
  fun d hd => (h' d hd).trans (h d hd)

def ExtraArraysBound (e : A ↪ D) (B : ℕ) (P : Registers S D) : Prop :=
  ∀ d,(∀ a,e a ≠ d) → (P.array d).length≤B ∧ ∀ n∈P.array d,n≤B

theorem ExtraArrayFrame.bound {e : A ↪ D} {P Q : Registers S D} {B : ℕ}
    (h : ExtraArrayFrame e P Q) (hB : ExtraArraysBound e B P) : ExtraArraysBound e B Q := by
  intro d hd
  rw [h d hd]
  exact hB d hd

theorem arrayView_bounded (e : A ↪ D) {B : ℕ} {P : Registers S D} (hP : Bounded B P) :
    Bounded B (arrayView e P) :=
  ⟨hP.scalar,fun a => hP.length (e a),fun a n hn => hP.cell (e a) n hn⟩

theorem relabelArray_bounded (e : A ↪ D) (M : Registers S A) (P : Registers S D) (B : ℕ)
    (hv : arrayView e P=M) (hM : Bounded B M) (hExtra : ExtraArraysBound e B P) :
    Bounded B P := by
  refine ⟨?_,?_,?_⟩
  · intro s
    change (arrayView e P).scalar s≤B
    rw [hv]; exact hM.scalar s
  · intro d
    by_cases he : ∃ a,e a=d
    · obtain ⟨a,rfl⟩ := he
      change ((arrayView e P).array a).length≤B
      rw [hv]; exact hM.length a
    · exact (hExtra d (fun a ha => he ⟨a,ha⟩)).1
  · intro d n hn
    by_cases he : ∃ a,e a=d
    · obtain ⟨a,rfl⟩ := he
      change n∈(arrayView e P).array a at hn
      rw [hv] at hn
      exact hM.cell a n hn
    · exact (hExtra d (fun a ha => he ⟨a,ha⟩)).2 n hn

variable [DecidableEq S] [DecidableEq A] [DecidableEq D]

omit [DecidableEq A] [DecidableEq D] in
theorem arrayView_setScalar (e : A ↪ D) (P : Registers S D) (s : S) (n : ℕ) :
    arrayView e (P.setScalar s n)=(arrayView e P).setScalar s n := rfl

omit [DecidableEq S] in
theorem arrayView_setArray (e : A ↪ D) (P : Registers S D) (a : A) (v : List ℕ) :
    arrayView e (P.setArray (e a) v)=(arrayView e P).setArray a v := by
  unfold arrayView Registers.setArray
  congr 1
  funext b
  by_cases h : b=a
  · subst b; simp
  · have he : e b ≠ e a := fun hh => h (e.injective hh)
    simp [h,he]

omit [DecidableEq S] [DecidableEq A] in
theorem setArray_extra (e : A ↪ D) (P : Registers S D) (a : A) (v : List ℕ) :
    ExtraArrayFrame e P (P.setArray (e a) v) := by
  intro d hd
  simp [Registers.setArray,Ne.symm (hd a)]

theorem Exec.relabelArray_correct {B : ℕ} {p : Cmd S A} {M N : Registers S A} {t : ℕ}
    (h : Exec B p M N t) (e : A ↪ D) (P : Registers S D)
    (hv : arrayView e P=M) (hExtra : ExtraArraysBound e B P) :
    ∃ Q,Exec B (p.relabelArray e) P Q t ∧ arrayView e Q=N ∧ ExtraArrayFrame e P Q := by
  induction h generalizing P with
  | skip M => exact ⟨P,.skip P,hv,fun _ _ => rfl⟩
  | assign M op dst x y hM =>
    have hP := relabelArray_bounded e M P B hv hM hExtra
    have hx : P.scalar x=M.scalar x := congrFun (congrArg Registers.scalar hv) x
    have hy : P.scalar y=M.scalar y := congrFun (congrArg Registers.scalar hv) y
    let Q := P.setScalar dst (op.eval (M.scalar x) (M.scalar y))
    refine ⟨Q,?_,?_,fun _ _ => rfl⟩
    · simpa only [Cmd.relabelArray,Q,← hx,← hy] using Exec.assign P op dst x y hP
    · simp only [Q,arrayView_setScalar,hv]
  | const M dst n hM hn =>
    exact ⟨P.setScalar dst n,.const P dst n (relabelArray_bounded e M P B hv hM hExtra) hn,
      by rw [arrayView_setScalar,hv],fun _ _ => rfl⟩
  | copy M src dst hd hM =>
    have hP := relabelArray_bounded e M P B hv hM hExtra
    have hs : P.scalar src=M.scalar src := congrFun (congrArg Registers.scalar hv) src
    let Q := P.setScalar dst (M.scalar src)
    exact ⟨Q,by simpa only [Cmd.relabelArray,Q,hs] using Exec.copy P src dst hd hP,
      by simp only [Q,arrayView_setScalar,hv],fun _ _ => rfl⟩
  | get M a idx dst hd hM hi =>
    have hP := relabelArray_bounded e M P B hv hM hExtra
    have hs : P.scalar idx=M.scalar idx := congrFun (congrArg Registers.scalar hv) idx
    have ha : P.array (e a)=M.array a := congrFun (congrArg Registers.array hv) a
    have hi' : P.scalar idx<(P.array (e a)).length := by rwa [hs,ha]
    let Q := P.setScalar dst ((M.array a)[M.scalar idx]'hi)
    refine ⟨Q,?_,by simp only [Q,arrayView_setScalar,hv],fun _ _ => rfl⟩
    simpa only [Cmd.relabelArray,Q,hs,ha] using Exec.get P (e a) idx dst hd hP hi'
  | put M a idx src hd hM hi =>
    have hP := relabelArray_bounded e M P B hv hM hExtra
    have hs : P.scalar idx=M.scalar idx := congrFun (congrArg Registers.scalar hv) idx
    have hsrc : P.scalar src=M.scalar src := congrFun (congrArg Registers.scalar hv) src
    have ha : P.array (e a)=M.array a := congrFun (congrArg Registers.array hv) a
    have hi' : P.scalar idx<(P.array (e a)).length := by rwa [hs,ha]
    let Q := P.setArray (e a) ((M.array a).set (M.scalar idx) (M.scalar src))
    refine ⟨Q,?_,by simp only [Q,arrayView_setArray,hv],setArray_extra _ _ _ _⟩
    simpa only [Cmd.relabelArray,Q,hs,ha,hsrc] using Exec.put P (e a) idx src hd hP hi'
  | cons M a src hM =>
    have hP := relabelArray_bounded e M P B hv hM hExtra
    have hs : P.scalar src=M.scalar src := congrFun (congrArg Registers.scalar hv) src
    have ha : P.array (e a)=M.array a := congrFun (congrArg Registers.array hv) a
    let Q := P.setArray (e a) (M.scalar src::M.array a)
    exact ⟨Q,by simpa only [Cmd.relabelArray,Q,hs,ha] using Exec.cons P (e a) src hP,
      by simp only [Q,arrayView_setArray,hv],setArray_extra _ _ _ _⟩
  | tail M a v vs hM he =>
    have hP := relabelArray_bounded e M P B hv hM hExtra
    have ha : P.array (e a)=M.array a := congrFun (congrArg Registers.array hv) a
    exact ⟨P.setArray (e a) vs,Exec.tail P (e a) v vs hP (ha.trans he),
      by rw [arrayView_setArray,hv],setArray_extra _ _ _ _⟩
  | clearArray M a hM =>
    exact ⟨P.setArray (e a) [],Exec.clearArray P (e a) (relabelArray_bounded e M P B hv hM hExtra),
      by rw [arrayView_setArray,hv],setArray_extra _ _ _ _⟩
  | seq hp hq ihp ihq =>
    obtain ⟨Q,hQ,hQv,hQf⟩ := ihp P hv hExtra
    obtain ⟨Z,hZ,hZv,hZf⟩ := ihq Q hQv (hQf.bound hExtra)
    exact ⟨Z,.seq hQ hZ,hZv,hQf.trans hZf⟩
  | ifTrue hr hp ih =>
    obtain ⟨Q,hQ,hQv,hQf⟩ := ih P hv hExtra
    exact ⟨Q,.ifTrue (by change 0<(arrayView e P).scalar _; rwa [hv]) hQ,hQv,hQf⟩
  | ifFalse hr hq ih =>
    obtain ⟨Q,hQ,hQv,hQf⟩ := ih P hv hExtra
    exact ⟨Q,.ifFalse (by change (arrayView e P).scalar _=0; rwa [hv]) hQ,hQv,hQf⟩
  | whileFalse hr =>
    exact ⟨P,.whileFalse (by change (arrayView e P).scalar _=0; rwa [hv]),hv,fun _ _ => rfl⟩
  | whileTrue hr hp hw ihp ihw =>
    obtain ⟨Q,hQ,hQv,hQf⟩ := ihp P hv hExtra
    obtain ⟨Z,hZ,hZv,hZf⟩ := ihw Q hQv (hQf.bound hExtra)
    exact ⟨Z,.whileTrue (by change 0<(arrayView e P).scalar _; rwa [hv]) hQ hZ,hZv,hQf.trans hZf⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
