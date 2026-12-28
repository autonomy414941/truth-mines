module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseBuildLoop
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.StraightExecution
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterEquality

/-! Actual occurrence-table search used to initialize the canonical
clause bitset. It never compares the numerical value of original
variable names, only their verified dense labels. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterOccurrenceSearch

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Target clause and digit, index and remainder, three fetched values,
signed-digit scratch, two equality bits, equality scratch, found bit. -/
abbrev Roles (S : Type) := Fin 12 ↪ S
/-- Dense labels, signs, and clause indices. -/
abbrev Arrays (A : Type) := Fin 3 ↪ A

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 12} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 12} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def valueAt (a : Arrays A) (M : Registers S A) (j : Fin 3) (i : ℕ) : ℕ :=
  (M.array (a j))[i]?.getD 0

def signedDigit (a : Arrays A) (M : Registers S A) (i : ℕ) : ℕ :=
  2*valueAt a M 0 i+valueAt a M 1 i+1

structure Layout (a : Arrays A) (M : Registers S A) (B : ℕ) : Prop where
  length_eq : ∀ j, (M.array (a j)).length=(M.array (a 0)).length
  length_bound : (M.array (a 0)).length≤B
  size : ∀ j, (encodeCells (M.array (a j))).length≤B
  values : ∀ j x, x ∈ M.array (a j) → x≤B
  digit : ∀ i<(M.array (a 0)).length, signedDigit a M i≤B

structure Data (r : Roles S) (a : Arrays A) (M : Registers S A) (B : ℕ) : Prop where
  layout : Layout a M B
  bound : ∀ j, M.scalar (r j)≤B
  scratch : M.scalar (r 10)=0
  found : M.scalar (r 11)≤1

omit [DecidableEq S] [DecidableEq A] in
theorem Layout.congr {a : Arrays A} {M N : Registers S A} {B : ℕ}
    (h : Layout a M B) (he : ∀ a, N.array a=M.array a) : Layout a N B := by
  constructor
  · intro j; simp [he,h.length_eq]
  · simpa [he] using h.length_bound
  · intro j; simpa [he] using h.size j
  · intro j x hx; exact h.values j x (by simpa [he] using hx)
  · intro i hi; simpa [signedDigit,valueAt,he] using h.digit i (by simpa [he] using hi)

omit [DecidableEq S] [DecidableEq A] in
theorem Layout.congr_sources {a : Arrays A} {M N : Registers S A} {B : ℕ}
    (h : Layout a M B) (he : ∀ j : Fin 3, N.array (a j)=M.array (a j)) : Layout a N B := by
  constructor
  · intro j; simp [he,h.length_eq]
  · simpa [he] using h.length_bound
  · intro j; simpa [he] using h.size j
  · intro j x hx; exact h.values j x (by simpa [he] using hx)
  · intro i hi; simpa [signedDigit,valueAt,he] using h.digit i (by simpa [he] using hi)

def load (r : Roles S) (a : Arrays A) : RegCmd S A :=
  .seq (.get (a 2) (r 2) (r 4) (ne r (by decide)))
    (.seq (.get (a 0) (r 2) (r 5) (ne r (by decide)))
      (.seq (.get (a 1) (r 2) (r 6) (ne r (by decide)))
        (.seq (.copy (r 5) (r 7) (ne r (by decide)))
          (.seq (.add (r 5) (r 7)) (.seq (.add (r 6) (r 7)) (.inc (r 7)))))))

def finish (r : Roles S) : RegCmd S A :=
  .ifNonzero (r 8) (.ifNonzero (r 9) (.seq (.clear (r 11)) (.inc (r 11))) .skip) .skip

def step (r : Roles S) (a : Arrays A) : RegCmd S A :=
  .seq (load r a)
    (.seq (markEQ (r 4) (r 0) (r 8) (r 10) (ne r (by decide)) (ne r (by decide)))
      (.seq (markEQ (r 7) (r 1) (r 9) (r 10) (ne r (by decide)) (ne r (by decide)))
        (finish r)))

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (a : Arrays A) (x : S)
    (h4 : r 4≠x) (h5 : r 5≠x) (h6 : r 6≠x) (h7 : r 7≠x) (h8 : r 8≠x)
    (h9 : r 9≠x) (h10 : r 10≠x) (h11 : r 11≠x) :
    ¬ (step r a : RegCmd S A).writesScalar x := by
  simp [step,load,markEQ,markGE,finish,RegCmd.writesScalar,h4,h5,h6,h7,h8,h9,h10,h11]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (a : Arrays A) (x : A) :
    ¬ (step r a : RegCmd S A).writesArray x := by
  simp [step,load,markEQ,markGE,finish,RegCmd.writesArray]

theorem step_exec (r : Roles S) (a : Arrays A) (B : ℕ) (M : Registers S A)
    (h : Data r a M B) (hB : 1 ≤ B) (hi : M.scalar (r 2)<(M.array (a 0)).length) :
    ∃ N t, t ≤ 500*(B+3) ∧ RegExec (step r a) M N t ∧ Data r a N B ∧
      N.scalar (r 11)=
        (if valueAt a M 2 (M.scalar (r 2))=M.scalar (r 0) ∧
            signedDigit a M (M.scalar (r 2))=M.scalar (r 1) then 1 else M.scalar (r 11)) := by
  let i := M.scalar (r 2)
  let c := valueAt a M 2 i
  let l := valueAt a M 0 i
  let p := valueAt a M 1 i
  let v := signedDigit a M i
  have hv : v=2*l+p+1 := rfl
  have hix (j : Fin 3) : i < (M.array (a j)).length := by rw [h.layout.length_eq]; exact hi
  have hat (j : Fin 3) :
      valueAt a M j i = (M.array (a j))[i]'(hix j) := by
    simp [valueAt,List.getElem?_eq_getElem (hix j)]
  have hab (j : Fin 3) : valueAt a M j i≤B := by
    rw [hat j]
    exact h.layout.values _ _ (List.getElem_mem (hix j))
  have hvb := h.layout.digit i hi
  let P := (((M.setScalar (r 4) c).setScalar (r 5) l).setScalar (r 6) p).setScalar (r 7) v
  let cost (j : Fin 3) (s : Fin 12) :=
    (2*M.scalar (r s)+1)+(9*(encodeCells (M.array (a j))).length+10*i+10)
  let t := cost 2 4+(cost 0 5+(cost 1 6+
    (((2*M.scalar (r 7)+1)+(5*l+2))+((7*l+3)+((7*p+3)+1)))))
  have h₁ : RegExec (load r a) M P t := by
    apply RegCmd.evalStraight_correct
    simp [load,RegCmd.evalStraight,c,l,p,v,i,hix,hat,P,t,cost,Registers.setScalar_idem,signedDigit]
    congr 1
    omega
  have hP (j : Fin 12) : P.scalar (r j) ≤ B := by
    by_cases h4 : j=4
    · subst j; simpa [P,c] using hab 2
    by_cases h5 : j=5
    · subst j; simpa [P,l] using hab 0
    by_cases h6 : j=6
    · subst j; simpa [P,p] using hab 1
    by_cases h7 : j=7
    · subst j; simpa [P,v] using hvb
    simpa [P,h4,h5,h6,h7] using h.bound j
  have hP10 : P.scalar (r 10)=0 := by simp [P,h.scratch]
  obtain ⟨n,hn,h₂⟩ := markEQ_exec P (r 4) (r 0) (r 8) (r 10)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) hP10
  have hP4 : P.scalar (r 4)=c := by simp [P]
  have hP0 : P.scalar (r 0)=M.scalar (r 0) := by simp [P]
  rw [hP4,hP0] at h₂
  let Q := P.setScalar (r 8) (if c=M.scalar (r 0) then 1 else 0)
  have hQ10 : Q.scalar (r 10)=0 := by simp [Q,hP10]
  obtain ⟨u,hu,h₃⟩ := markEQ_exec Q (r 7) (r 1) (r 9) (r 10)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) hQ10
  have hQ7 : Q.scalar (r 7)=v := by simp [Q,P]
  have hQ1 : Q.scalar (r 1)=M.scalar (r 1) := by simp [Q,P]
  rw [hQ7,hQ1] at h₃
  let U := Q.setScalar (r 9) (if v=M.scalar (r 1) then 1 else 0)
  let N := if (c=M.scalar (r 0) ∧ v=M.scalar (r 1)) then U.setScalar (r 11) 1 else U
  have hU8 : U.scalar (r 8)=(if c=M.scalar (r 0) then 1 else 0) := by simp [U,Q]
  have hU9 : U.scalar (r 9)=(if v=M.scalar (r 1) then 1 else 0) := by simp [U]
  have hU11 : U.scalar (r 11)=M.scalar (r 11) := by simp [U,Q,P]
  have h₄ : ∃ w≤6, RegExec (finish r) U N w := by
    by_cases hc : c=M.scalar (r 0) <;> by_cases hd : v=M.scalar (r 1)
    · refine ⟨2*M.scalar (r 11)+4,by have := h.found; omega,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finish,RegCmd.evalStraight,hU8,hU9,hU11,hc,hd,N,Registers.setScalar_idem]; omega
    · refine ⟨3,by decide,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finish,RegCmd.evalStraight,hU8,hU9,hc,hd,N]
    · refine ⟨2,by decide,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finish,RegCmd.evalStraight,hU8,hc,N]
    · refine ⟨2,by decide,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finish,RegCmd.evalStraight,hU8,hc,N]
  obtain ⟨w,hw,h₄⟩ := h₄
  have hh : RegExec (step r a) M N (t+(n+(u+w))) := RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ h₄))
  have ha (x : A) := hh.array_preserved x (step_writesArray r a x)
  have hN11 : N.scalar (r 11)=(if c=M.scalar (r 0) ∧ v=M.scalar (r 1) then 1 else M.scalar (r 11)) := by
    by_cases hp : c=M.scalar (r 0) ∧ v=M.scalar (r 1) <;> simp [N,hp,hU11]
  refine ⟨N,t+(n+(u+w)),?_,hh,?_,hN11⟩
  · have hcost (j : Fin 3) (s : Fin 12) : cost j s ≤ 21*B+11 := by
      have := h.layout.size j
      have := h.bound s
      have := h.bound 2
      dsimp [cost,i]; omega
    have ht2 := hcost 2 4; have ht0 := hcost 0 5; have ht1 := hcost 1 6
    have hl := hab 0; have hp := hab 1; have h7 := h.bound 7
    have ht : t ≤ 200*(B+3) := by dsimp [t]; omega
    have hn' : n≤120*(B+3) := hn.trans (by have := hP 4; have := hP 0; have := hP 8; omega)
    have hu' : u≤120*(B+3) := hu.trans (by
      have hb7 := hP 7; have hb1 := hP 1; have hb9 := hP 9
      simp [Q]; omega)
    omega
  · refine ⟨h.layout.congr ha,?_,?_,?_⟩
    · intro j
      by_cases hj8 : j=8
      · subst j
        by_cases hp : c=M.scalar (r 0) ∧ v=M.scalar (r 1) <;> simp [N,hp,hU8] <;> (try split) <;> omega
      by_cases hj9 : j=9
      · subst j
        by_cases hp : c=M.scalar (r 0) ∧ v=M.scalar (r 1) <;> simp [N,hp,hU9] <;> (try split) <;> omega
      by_cases hj11 : j=11
      · subst j; rw [hN11]; have := h.found; split <;> omega
      by_cases hp : c=M.scalar (r 0) ∧ v=M.scalar (r 1) <;> simpa [N,U,Q,hp,hj8,hj9,hj11] using hP j
    · by_cases hp : c=M.scalar (r 0) ∧ v=M.scalar (r 1) <;> simp [N,U,Q,hp,hP10]
    · rw [hN11]; split <;> [omega;exact h.found]

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterOccurrenceSearch
