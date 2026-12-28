module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterNativeClauseLoop
public import TruthMines.Core.Complexity.SubexponentialSAT.FamilyBits

/-! Actual initialization of the canonical family bitset. Each native
clause, including an empty clause, is encoded once and its
corresponding bit is set. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyInit

open FiniteStackTM2.Structured RegisterOccurrenceSearch CookLevin Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Native clause subroutine roles 0,...,18; literal count, outer
clause countdown, mark bit. -/
abbrev Roles (S : Type) := Fin 22 ↪ S
/-- Labels, signs, clause indices, and the family bitset. -/
abbrev Arrays (A : Type) := Fin 4 ↪ A

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 22} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 22} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def clauseRoles (r : Roles S) : RegisterNativeClause.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 22 → ℕ) (r.injective h))⟩

def sourceArrays (a : Arrays A) : RegisterOccurrenceSearch.Arrays A :=
  ⟨fun i => a ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (a.injective h))⟩

omit [DecidableEq S] in
@[simp] theorem clauseRoles_apply (r : Roles S) (i : Fin 19) :
    clauseRoles r i=r ⟨i.val,by omega⟩ := rfl

omit [DecidableEq A] in
@[simp] theorem sourceArrays_apply (a : Arrays A) (i : Fin 3) :
    sourceArrays a i=a ⟨i.val,by omega⟩ := rfl

def prepare (r : Roles S) : RegCmd S A :=
  .seq (.clear (r 1)) (.seq (.inc (r 1))
    (.seq (.copy (r 19) (r 12) (ne r (by decide)))
    (.seq (.copy (r 19) (r 13) (ne r (by decide)))
    (.seq (.inc (r 13)) (.seq (.inc (r 13))
    (.seq (.clear (r 14)) (.seq (.clear (r 15)) (.seq (.inc (r 15)) (.clear (r 17))))))))))

def mark (r : Roles S) (a : Arrays A) : RegCmd S A :=
  .seq (.clear (r 21)) (.seq (.inc (r 21)) (.put (a 3) (r 14) (r 21) (ne r (by decide))))

def step (r : Roles S) (a : Arrays A) : RegCmd S A :=
  .seq (prepare r) (.seq (RegisterNativeClause.construct (clauseRoles r) (sourceArrays a)) (mark r a))

structure Data (r : Roles S) (a : Arrays A) (M : Registers S A) (B : ℕ)
    (φ : CNF) (d : ℕ) (L : Labeling φ d) : Prop where
  layout : RegisterOccurrenceSearch.Layout (sourceArrays a) M B
  records : NativeRecords (sourceArrays a) M φ d L
  bound : ∀ i : Fin 22, M.scalar (r i)≤B
  literalCount : M.scalar (r 19)=2*d
  count : M.scalar (r 18)=(M.array (a 0)).length

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (a : Arrays A) (x : S)
    (h : ∀ i : Fin 22, 1 ≤ i.val → i.val < 18 → r i≠x) (h21 : r 21≠x) :
    ¬ (step r a : RegCmd S A).writesScalar x := by
  have hn := RegisterNativeClause.construct_writesScalar (clauseRoles r) (sourceArrays a) x
    (fun i h1 h18 => h ⟨i.val,by omega⟩ h1 h18)
  have h1 := h 1 (by decide) (by decide); have h12 := h 12 (by decide) (by decide)
  have h13 := h 13 (by decide) (by decide); have h14 := h 14 (by decide) (by decide)
  have h15 := h 15 (by decide) (by decide); have h17 := h 17 (by decide) (by decide)
  simp [step,prepare,mark,RegCmd.writesScalar,hn,h1,h12,h13,h14,h15,h17,h21]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (a : Arrays A) (x : A) (hx : a 3≠x) :
    ¬ (step r a : RegCmd S A).writesArray x := by
  simp [step,prepare,mark,RegCmd.writesArray,RegisterNativeClause.construct_writesArray,hx]

def prepState (r : Roles S) (M : Registers S A) : Registers S A :=
  (((((M.setScalar (r 1) 1).setScalar (r 12) (M.scalar (r 19))).setScalar
      (r 13) (M.scalar (r 19)+2)).setScalar (r 14) 0).setScalar (r 15) 1).setScalar (r 17) 0

theorem prepare_exec (r : Roles S) (a : Arrays A) (B : ℕ)
    (φ : CNF) (d : ℕ) (L : Labeling φ d) (j : Fin φ.length) (M : Registers S A)
    (hd : Data r a M B φ d L) (hj : M.scalar (r 0)=j.val) (hB : 2*d+2≤B) :
    ∃ t ≤ 40*(B+3), RegExec (prepare r) M (prepState r M) t ∧
      Data r a (prepState r M) B φ d L ∧
      RegisterClauseBuild.BuildData (RegisterNativeClause.buildRoles (clauseRoles r))
        (prepState r M) B (2*d) (L.indexedClause j) 1 ∧
      RegisterNativeClause.OuterData (clauseRoles r) (sourceArrays a) (prepState r M) B φ d L j ∧
      (prepState r M).scalar (r 1)=1 ∧ (prepState r M).scalar (r 12)=2*d := by
  let P := prepState r M
  let t := (2*M.scalar (r 1)+1)+(1+(((2*M.scalar (r 12)+1)+(5*M.scalar (r 19)+2))+
    (((2*M.scalar (r 13)+1)+(5*M.scalar (r 19)+2))+(1+(1+((2*M.scalar (r 14)+1)+
      ((2*M.scalar (r 15)+1)+(1+(2*M.scalar (r 17)+1)))))))))
  have hh : RegExec (prepare r) M P t := by
    apply RegCmd.evalStraight_correct
    simp [prepare,RegCmd.evalStraight,P,prepState,t,Registers.setScalar_idem]
  have hP (i : Fin 22) : P.scalar (r i)≤B := by
    by_cases h1 : i=1
    · subst i; simp [P,prepState]; omega
    by_cases h12 : i=12
    · subst i; simpa [P,prepState] using hd.bound 19
    by_cases h13 : i=13
    · subst i; simpa [P,prepState,hd.literalCount] using hB
    by_cases h14 : i=14
    · subst i; simp [P,prepState]
    by_cases h15 : i=15
    · subst i; simp [P,prepState]; omega
    by_cases h17 : i=17
    · subst i; simp [P,prepState]
    simpa [P,prepState,h1,h12,h13,h14,h15,h17] using hd.bound i
  have hPdata : Data r a P B φ d L :=
    ⟨hd.layout.congr (fun _ => rfl),hd.records.congr (fun _ => rfl),hP,
      by simp [P,prepState,hd.literalCount],by simp [P,prepState,hd.count]⟩
  have hPbuild : RegisterClauseBuild.BuildData (RegisterNativeClause.buildRoles (clauseRoles r))
      P B (2*d) (L.indexedClause j) 1 := by
    constructor
    · intro i; exact hP ⟨(RegisterNativeClause.buildIndex i).val,by omega⟩
    · decide
    · change P.scalar (r 13)=clauseBase (2*d)
      simp [P,prepState,hd.literalCount,clauseBase]
    · change P.scalar (r 14)=_
      simp [P,prepState,positionalValue]
    · change P.scalar (r 15)=_
      simp [P,prepState]
    · change P.scalar (r 17)=0
      simp [P,prepState]
  have hPouter : RegisterNativeClause.OuterData (clauseRoles r) (sourceArrays a) P B φ d L j :=
    ⟨hPdata.layout,hPdata.records,fun i _ => hP ⟨i.val,by omega⟩,
      by change P.scalar (r 0)=j.val; simp [P,prepState,hj],
      by exact hPdata.count⟩
  refine ⟨t,?_,hh,hPdata,hPbuild,hPouter,by simp [prepState],by simp [prepState,hd.literalCount]⟩
  have hb1 := hd.bound 1; have hb12 := hd.bound 12; have hb13 := hd.bound 13
  have hb14 := hd.bound 14; have hb15 := hd.bound 15; have hb17 := hd.bound 17; have hb19 := hd.bound 19
  dsimp [t]; omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyInit
