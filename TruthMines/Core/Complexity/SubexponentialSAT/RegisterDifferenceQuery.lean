module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalLoop

/-! Resettable canonical difference constructor, used for both
flower hearts and all petals. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterDifferenceQuery

open FiniteStackTM2.Structured Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 21 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 21} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 21} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def petalRoles (r : Roles S) : RegisterPetal.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 21 → ℕ) (r.injective h))⟩

omit [DecidableEq S] in
@[simp] theorem petalRoles_apply (r : Roles S) (i : Fin 20) :
    petalRoles r i=r ⟨i.val,by omega⟩ := rfl

def prepare (r : Roles S) : RegCmd S A :=
  .seq (.clear (r 11)) (.seq (.inc (r 11))
    (.seq (.copy (r 20) (r 17) (ne r (by decide)))
      (.seq (.clear (r 13)) (.seq (.clear (r 14)) (.seq (.inc (r 14)) (.clear (r 19)))))))

def difference (r : Roles S) (k : ℕ) : RegCmd S A :=
  .seq (prepare r) (RegisterPetal.construct (petalRoles r) k)

omit [DecidableEq S] [DecidableEq A] in
theorem difference_writesScalar (r : Roles S) (k : ℕ) (x : S)
    (h : ∀ i : Fin 21, i.val<20 → i≠9 → i≠10 → i≠12 → r i≠x) :
    ¬ (difference r k : RegCmd S A).writesScalar x := by
  have hm := RegisterPetal.member_writesScalar (A := A) (petalRoles r) k x
    (fun i hi => h ⟨i.val,by omega⟩ (by change i.val<20; omega)
      (fun he => by have hv := congrArg Fin.val he; change i.val=9 at hv; omega)
      (fun he => by have hv := congrArg Fin.val he; change i.val=10 at hv; omega)
      (fun he => by have hv := congrArg Fin.val he; change i.val=12 at hv; omega))
    (h 16 (by decide) (by decide) (by decide) (by decide))
    (h 18 (by decide) (by decide) (by decide) (by decide))
  have ha := RegisterClauseBuild.appendIf_writesScalar (A := A) (RegisterPetal.buildRoles (petalRoles r)) x
    (h 13 (by decide) (by decide) (by decide) (by decide))
    (h 14 (by decide) (by decide) (by decide) (by decide))
    (h 15 (by decide) (by decide) (by decide) (by decide))
    (h 19 (by decide) (by decide) (by decide) (by decide))
  have h11 := h 11 (by decide) (by decide) (by decide) (by decide)
  have h17 := h 17 (by decide) (by decide) (by decide) (by decide)
  have h13 := h 13 (by decide) (by decide) (by decide) (by decide)
  have h14 := h 14 (by decide) (by decide) (by decide) (by decide)
  have h19 := h 19 (by decide) (by decide) (by decide) (by decide)
  have hb0 : r ⟨(RegisterPetal.buildIndex 0).val,by omega⟩≠x := h11
  have hb1 : r ⟨(RegisterPetal.buildIndex 1).val,by omega⟩≠x := h17
  simp [difference,prepare,RegisterPetal.construct,RegisterClauseBuild.build,forRange,RegCmd.writesScalar,
    hm,ha,h11,h17,h13,h14,h19,hb0,hb1]

omit [DecidableEq S] [DecidableEq A] in
theorem difference_writesArray (r : Roles S) (k : ℕ) (a : A) :
    ¬ (difference r k : RegCmd S A).writesArray a := by
  simp [difference,prepare,RegisterPetal.construct,RegisterClauseBuild.build,forRange,RegCmd.writesArray,
    RegisterPetal.member_writesArray,RegisterClauseBuild.appendIf_writesArray]

def diffCost (B m k : ℕ) : ℕ :=
  30*(B+3)+(700*(B+3)*(B+3)*(k+1)+101*(B+3)*(B+3)+3)*m+1

theorem difference_exec (r : Roles S) (k B m z w : ℕ) (M : Registers S A)
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : ∀ i, M.scalar (r i)≤B)
    (hm : M.scalar (r 20)=m) (hb : M.scalar (r 10)=clauseBase m)
    (hz : M.scalar (r 9)=z) (hw : M.scalar (r 12)=w) :
    ∃ N t, t≤diffCost B m k ∧ RegExec (difference r k) M N t ∧
      (∀ i, N.scalar (r i)≤B) ∧ (∀ a, N.array a=M.array a) ∧
      N.scalar (r 13)=clauseCode k (decodeClause m k z \ decodeClause m k w) := by
  let P := ((((M.setScalar (r 11) 1).setScalar (r 17) m).setScalar
    (r 13) 0).setScalar (r 14) 1).setScalar (r 19) 0
  let t := (2*M.scalar (r 11)+1)+(1+(((2*M.scalar (r 17)+1)+(5*M.scalar (r 20)+2))+
    ((2*M.scalar (r 13)+1)+((2*M.scalar (r 14)+1)+(1+(2*M.scalar (r 19)+1))))))
  have h₁ : RegExec (prepare r) M P t := by
    apply RegCmd.evalStraight_correct
    simp [prepare,RegCmd.evalStraight,P,t,hm,Registers.setScalar_idem]
  have hP (i : Fin 21) : P.scalar (r i)≤B := by
    by_cases h11 : i=11
    · subst i; simp [P]; omega
    by_cases h17 : i=17
    · subst i; simp [P]; omega
    by_cases h13 : i=13
    · subst i; simp [P]
    by_cases h14 : i=14
    · subst i; simp [P]; omega
    by_cases h19 : i=19
    · subst i; simp [P]
    simpa [P,h11,h17,h13,h14,h19] using h i
  have hPd : RegisterClauseBuild.BuildData (RegisterPetal.buildRoles (petalRoles r)) P B m
      (decodeClause m k z \ decodeClause m k w) 1 := by
    constructor
    · intro i; exact hP ⟨(RegisterPetal.buildIndex i).val,by omega⟩
    · decide
    · change P.scalar (r 10)=clauseBase m
      simp [P,hb]
    · change P.scalar (r 13)=_
      simp [P,positionalValue]
    · change P.scalar (r 14)=_
      simp [P]
    · change P.scalar (r 19)=0
      simp [P]
  have hQ : RegisterPetal.OuterData (petalRoles r) P B z w :=
    ⟨fun i _ => hP ⟨i.val,by omega⟩,by change P.scalar (r 9)=z; simp [P,hz],
      by change P.scalar (r 12)=w; simp [P,hw]⟩
  obtain ⟨N,u,hu,h₂,hN,_,_,hc⟩ := RegisterPetal.construct_exec (petalRoles r) k B m z w hB hmB P hPd hQ
    (by change P.scalar (r 11)=1; simp [P]) (by change P.scalar (r 17)=m; simp [P])
  have hh : RegExec (difference r k) M N (t+u) := RegExec.seq h₁ h₂
  refine ⟨N,t+u,?_,hh,?_,fun a => hh.array_preserved a (difference_writesArray r k a),hc⟩
  · have hb11 := h 11; have hb17 := h 17; have hb20 := h 20; have hb13 := h 13; have hb14 := h 14; have hb19 := h 19
    have ht : t≤30*(B+3) := by dsimp [t]; omega
    unfold diffCost
    omega
  · intro i
    by_cases hi : i.val<20
    · exact hN ⟨i.val,hi⟩
    · have he : i=20 := Fin.ext (by have := i.isLt; omega)
      subst i
      rw [hh.scalar_preserved _ (difference_writesScalar r k _ (fun l hl _ _ _ =>
        ne r (fun he => by have hv := congrArg Fin.val he; omega)))]
      exact h 20

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterDifferenceQuery
