module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedStraight

/-! Fixed arithmetic expression trees for the explicit finite count.
Every expression node is one bounded instruction. Scratch indices
are allocated from the finite syntax tree; no input-dependent
nonuniform program or arithmetic oracle is used. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured RegisterBinary

inductive Expr (S A : Type)
  | reg (x : S)
  | constant (n : ℕ)
  | lookup (a : A) (i : Expr S A)
  | binary (op : Op) (x y : Expr S A)

variable {S A R : Type}

def Expr.eval (M : Registers S A) : Expr S A→ℕ
  | .reg x => M.scalar x
  | .constant n => n
  | .lookup a i => (M.array a)[i.eval M]?.getD 0
  | .binary op x y => op.eval (x.eval M) (y.eval M)

def Expr.slots : Expr S A→ℕ
  | .reg _ | .constant _ => 1
  | .lookup _ i => i.slots+1
  | .binary _ x y => x.slots+y.slots+1

theorem Expr.slots_pos (e : Expr S A) : 0<e.slots := by cases e <;> simp [Expr.slots]

def Expr.zero (e : Expr S A) : Fin e.slots := ⟨0,e.slots_pos⟩

def Expr.Good (B : ℕ) (M : Registers S A) : Expr S A→Prop
  | .reg x => M.scalar x≤B
  | .constant n => n≤B
  | .lookup a i => i.Good B M ∧ i.eval M<(M.array a).length ∧ (Expr.lookup a i).eval M≤B
  | .binary op x y => x.Good B M ∧ y.Good B M ∧ op.eval (x.eval M) (y.eval M)≤B

theorem Expr.good_bound {B : ℕ} {M : Registers S A} {e : Expr S A} (h : e.Good B M) : e.eval M≤B := by
  cases e
  · exact h
  · exact h
  · exact h.2.2
  · exact h.2.2

def viewState (e : S ↪ R) (M : Registers R A) : Registers S A :=
  ⟨fun x => M.scalar (e x),M.array⟩

def offsetEmb {m n : ℕ} (off : ℕ) (h : off+m≤n) : Fin m ↪ Fin n :=
  ⟨fun i => ⟨off+i.val,by have := i.isLt; omega⟩,fun i j h => Fin.ext (by
    have hh := congrArg Fin.val h
    change off+i.val=off+j.val at hh
    omega)⟩

@[simp] theorem offsetEmb_val {m n : ℕ} (off : ℕ) (h : off+m≤n) (i : Fin m) :
    (offsetEmb off h i).val=off+i.val := rfl

def lookupRoles (a : A) (i : Expr S A) (r : Fin (.lookup a i : Expr S A).slots ↪ R) :
    Fin i.slots ↪ R := (offsetEmb 1 (by simp [Expr.slots]; omega)).trans r

def leftRoles (op : Op) (x y : Expr S A) (r : Fin (.binary op x y : Expr S A).slots ↪ R) :
    Fin x.slots ↪ R := (offsetEmb 1 (by simp [Expr.slots]; omega)).trans r

def rightRoles (op : Op) (x y : Expr S A) (r : Fin (.binary op x y : Expr S A).slots ↪ R) :
    Fin y.slots ↪ R := (offsetEmb (x.slots+1) (by simp [Expr.slots]; omega)).trans r

theorem lookup_ne (a : A) (i : Expr S A) (r : Fin (.lookup a i : Expr S A).slots ↪ R) (j : Fin i.slots) :
    lookupRoles a i r j≠r (Expr.zero (.lookup a i)) := by
  intro he
  have h := congrArg Fin.val (r.injective he)
  change 1+j.val=0 at h
  omega

theorem left_ne (op : Op) (x y : Expr S A) (r : Fin (.binary op x y : Expr S A).slots ↪ R) (i : Fin x.slots) :
    leftRoles op x y r i≠r (Expr.zero (.binary op x y)) := by
  intro he
  have h := congrArg Fin.val (r.injective he)
  change 1+i.val=0 at h
  omega

theorem right_ne (op : Op) (x y : Expr S A) (r : Fin (.binary op x y : Expr S A).slots ↪ R) (i : Fin y.slots) :
    rightRoles op x y r i≠r (Expr.zero (.binary op x y)) := by
  intro he
  have h := congrArg Fin.val (r.injective he)
  change x.slots+1+i.val=0 at h
  omega

theorem right_left_ne (op : Op) (x y : Expr S A) (r : Fin (.binary op x y : Expr S A).slots ↪ R)
    (i : Fin y.slots) (j : Fin x.slots) : rightRoles op x y r i≠leftRoles op x y r j := by
  intro he
  have h := congrArg Fin.val (r.injective he)
  change x.slots+1+i.val=1+j.val at h
  have := j.isLt
  omega

/-- Allocate scratch from the size of the syntax, never from the
input. The resulting code is fixed when the expression is fixed. -/
def Expr.compile (b : S ↪ R) : (e : Expr S A) → (r : Fin e.slots ↪ R) →
    (∀ i x,r i≠b x) → BoundedLanguage.Cmd R A
  | .reg x,r,h => .copy (b x) (r (Expr.zero (.reg x))) (h _ x).symm
  | .constant n,r,_ => .const (r (Expr.zero (.constant n))) n
  | .lookup a i,r,h =>
    let u := lookupRoles a i r
    .seq (i.compile b u (fun _j x => h _ x))
      (.get a (u i.zero) (r (Expr.zero (.lookup a i))) (lookup_ne a i r _))
  | .binary op x y,r,h =>
    let u := leftRoles op x y r
    let v := rightRoles op x y r
    .seq (x.compile b u (fun _j t => h _ t))
      (.seq (y.compile b v (fun _j t => h _ t))
        (.assign op (r (Expr.zero (.binary op x y))) (u x.zero) (v y.zero)))

theorem Expr.compile_writesScalar (b : S ↪ R) (e : Expr S A) (r : Fin e.slots ↪ R)
    (h : ∀ i x,r i≠b x) (z : R) (hz : ∀ i,r i≠z) :
    ¬(e.compile b r h).writesScalar z := by
  induction e with
  | reg x => exact hz _
  | constant n => exact hz _
  | lookup a i ih =>
    simp only [Expr.compile,BoundedLanguage.Cmd.writesScalar,not_or]
    exact ⟨ih _ _ (fun j => hz _),hz _⟩
  | binary op x y ihx ihy =>
    simp only [Expr.compile,BoundedLanguage.Cmd.writesScalar,not_or]
    exact ⟨ihx _ _ (fun j => hz _),ihy _ _ (fun j => hz _),hz _⟩

theorem Expr.compile_writesArray (b : S ↪ R) (e : Expr S A) (r : Fin e.slots ↪ R)
    (h : ∀ i x,r i≠b x) (a : A) : ¬(e.compile b r h).writesArray a := by
  induction e with
  | reg | constant => simp [Expr.compile,BoundedLanguage.Cmd.writesArray]
  | lookup a' i ih =>
    simp only [Expr.compile,BoundedLanguage.Cmd.writesArray,or_false]
    exact ih _ _
  | binary op x y ihx ihy =>
    simp only [Expr.compile,BoundedLanguage.Cmd.writesArray,or_false,not_or]
    exact ⟨ihx _ _,ihy _ _⟩

variable [DecidableEq R] [DecidableEq A]

theorem view_of_exec {B : ℕ} {b : S ↪ R} {e : Expr S A} {r : Fin e.slots ↪ R}
    {h : ∀ i x,r i≠b x} {M N : Registers R A} {t : ℕ}
    (he : BoundedLanguage.Exec B (e.compile b r h) M N t) :
    viewState b N=viewState b M := by
  have hs : (fun x => N.scalar (b x))=(fun x => M.scalar (b x)) := funext fun x =>
    he.scalar_preserved _ (e.compile_writesScalar b r h _ (fun i => h i x))
  have ha : N.array=M.array := funext fun a => he.array_preserved _ (e.compile_writesArray b r h a)
  simp [viewState,hs,ha]

/-- Real execution of every well-defined bounded expression. The
number of high-level steps equals the finite number of syntax nodes. -/
theorem Expr.compile_exec (b : S ↪ R) (e : Expr S A) (r : Fin e.slots ↪ R)
    (h : ∀ i x,r i≠b x) (B : ℕ) (M : Registers R A)
    (hM : Bounded B M) (hg : e.Good B (viewState b M)) :
    ∃ N, BoundedLanguage.Exec B (e.compile b r h) M N e.slots ∧ Bounded B N ∧
      N.scalar (r e.zero)=e.eval (viewState b M) := by
  induction e generalizing M with
  | reg x =>
    exact ⟨_,BoundedLanguage.Exec.copy M (b x) (r (Expr.zero (.reg x))) (h _ x).symm hM,
      hM.setScalar _ _ hg,Registers.scalar_set_same _ _ _⟩
  | constant n =>
    exact ⟨_,BoundedLanguage.Exec.const M (r (Expr.zero (.constant n))) n hM hg,
      hM.setScalar _ _ hg,Registers.scalar_set_same _ _ _⟩
  | lookup a i ih =>
    let u := lookupRoles a i r
    obtain ⟨P,h₁,hP,hout⟩ := ih u (fun _j x => h _ x) M hM hg.1
    have hview : viewState b P=viewState b M := view_of_exec h₁
    have ha : P.array a=M.array a := congrFun (congrArg Registers.array hview) a
    have hi : P.scalar (u i.zero)<(P.array a).length := by rw [hout,ha]; exact hg.2.1
    let N := P.setScalar (r (Expr.zero (.lookup a i))) ((Expr.lookup a i).eval (viewState b M))
    have h₂ : BoundedLanguage.Exec B (.get a (u i.zero) (r (Expr.zero (.lookup a i))) (lookup_ne a i r _)) P N 1 := by
      have hh := BoundedLanguage.Exec.get P a (u i.zero) (r (Expr.zero (.lookup a i))) (lookup_ne a i r _) hP hi
      have he : (Expr.lookup a i).eval (viewState b M)=(P.array a)[P.scalar (u i.zero)] := by
        change (M.array a)[i.eval (viewState b M)]?.getD 0=_
        have ho : (P.array a)[P.scalar (u i.zero)]?.getD 0=(P.array a)[P.scalar (u i.zero)] := by
          simp [List.getElem?_eq_getElem hi]
        simpa only [hout,ha] using ho
      simpa [N,he] using hh
    exact ⟨N,BoundedLanguage.Exec.seq h₁ h₂,hP.setScalar _ _ hg.2.2,Registers.scalar_set_same _ _ _⟩
  | binary op x y ihx ihy =>
    let u := leftRoles op x y r
    let v := rightRoles op x y r
    obtain ⟨P,h₁,hP,hx⟩ := ihx u (fun _j t => h _ t) M hM hg.1
    have hview : viewState b P=viewState b M := view_of_exec h₁
    obtain ⟨Q,h₂,hQ,hy⟩ := ihy v (fun _j t => h _ t) P hP (by rw [hview]; exact hg.2.1)
    have hx' : Q.scalar (u x.zero)=x.eval (viewState b M) :=
      (h₂.scalar_preserved _ (y.compile_writesScalar b v _ _ (fun j => right_left_ne op x y r j _))).trans hx
    let N := Q.setScalar (r (Expr.zero (.binary op x y))) (op.eval (x.eval (viewState b M)) (y.eval (viewState b M)))
    have h₃ : BoundedLanguage.Exec B (.assign op (r (Expr.zero (.binary op x y))) (u x.zero) (v y.zero)) Q N 1 := by
      simpa [N,hx',hy,hview] using BoundedLanguage.Exec.assign Q op (r (Expr.zero (.binary op x y))) (u x.zero) (v y.zero) hQ
    have he : x.slots+(y.slots+1)=(Expr.binary op x y).slots := by simp [Expr.slots]; omega
    exact ⟨N,he ▸ BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃),
      hQ.setScalar _ _ hg.2.2,Registers.scalar_set_same _ _ _⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
