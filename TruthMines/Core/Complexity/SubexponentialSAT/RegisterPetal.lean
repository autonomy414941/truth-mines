module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseBuildLoop
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseStats

/-! Actual bounded construction of the canonical positional code for
the difference of two decoded clauses. The loop uses the generic
constructor with an explicit pair of Euclidean membership queries. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetal

open FiniteStackTM2.Structured Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 20 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 20} (h : i ≠ j) : r i ≠ r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 20} (h : i ≠ j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def statRoles (r : Roles S) : RegisterClauseStats.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 20 → ℕ) (r.injective h))⟩

def buildIndex : Fin 8 ↪ Fin 20 :=
  ⟨fun i => if i=0 then 11 else if i=1 then 17 else if i=2 then 10 else
    if i=3 then 13 else if i=4 then 14 else if i=5 then 15 else if i=6 then 19 else 18,
    by intro i j; fin_cases i <;> fin_cases j <;> decide⟩

def buildRoles (r : Roles S) : RegisterClauseBuild.Roles S := buildIndex.trans r

omit [DecidableEq S] in
@[simp] theorem buildRoles_apply (r : Roles S) (i : Fin 8) :
    buildRoles r i = r (buildIndex i) := rfl

omit [DecidableEq S] in
@[simp] theorem statRoles_apply (r : Roles S) (i : Fin 18) :
    statRoles r i = r ⟨i.val,by omega⟩ := rfl

abbrev first (r : Roles S) := RegisterClauseStats.first (statRoles r)
abbrev second (r : Roles S) := RegisterClauseStats.second (statRoles r)

def finish (r : Roles S) : RegCmd S A :=
  .seq (.clear (r 18)) (.ifNonzero (r 16) (.ifNonzero (r 6) .skip (.inc (r 18))) .skip)

def member (r : Roles S) (k : ℕ) : RegCmd S A :=
  .seq (RegisterDigitQuery.query (first r) k)
    (.seq (.copy (r 6) (r 16) (ne r (by decide)))
      (.seq (RegisterDigitQuery.query (second r) k) (finish r)))

omit [DecidableEq S] [DecidableEq A] in
theorem member_writesScalar (r : Roles S) (k : ℕ) (x : S)
    (h : ∀ i : Fin 20, i.val < 9 → r i ≠ x) (h16 : r 16 ≠ x) (h18 : r 18 ≠ x) :
    ¬ (member r k : RegCmd S A).writesScalar x := by
  have h₁ := RegisterDigitQuery.query_writesScalar (A := A) (first r) k x
    (fun i hi => h ⟨i.val,by omega⟩ hi)
  have h₂ := RegisterDigitQuery.query_writesScalar (A := A) (second r) k x (fun i hi => by
    rw [RegisterClauseStats.second_apply,RegisterClauseStats.secondIndex_of_lt i hi]
    exact h ⟨i.val,by omega⟩ hi)
  simp [member,finish,RegCmd.writesScalar,h₁,h₂,h16,h18]

omit [DecidableEq S] [DecidableEq A] in
theorem member_writesArray (r : Roles S) (k : ℕ) (a : A) :
    ¬ (member r k : RegCmd S A).writesArray a := by
  simp [member,finish,RegCmd.writesArray,RegisterDigitQuery.query_writesArray]

private theorem first_frame (r : Roles S) (k : ℕ) {M N : Registers S A} {t : ℕ}
    (h : RegExec (RegisterDigitQuery.query (first r) k) M N t)
    (i : Fin 20) (hi : 9 ≤ i.val) : N.scalar (r i)=M.scalar (r i) := by
  apply h.scalar_preserved
  apply RegisterDigitQuery.query_writesScalar
  intro j hj
  exact ne r (fun he => by have hh := congrArg Fin.val he; dsimp at hh; omega)

private theorem second_frame (r : Roles S) (k : ℕ) {M N : Registers S A} {t : ℕ}
    (h : RegExec (RegisterDigitQuery.query (second r) k) M N t)
    (i : Fin 20) (hi : 9 ≤ i.val) : N.scalar (r i)=M.scalar (r i) := by
  apply h.scalar_preserved
  apply RegisterDigitQuery.query_writesScalar
  intro j hj
  rw [RegisterClauseStats.second_apply,RegisterClauseStats.secondIndex_of_lt j hj]
  exact ne r (fun he => by have hh := congrArg Fin.val he; dsimp at hh; omega)

/-- One literal membership in the set difference, with complete
scratch initialization and actual step-count bound. -/
theorem member_exec (r : Roles S) (k B : ℕ) (M : Registers S A)
    (hB : ∀ i, M.scalar (r i) ≤ B) (hb : 0 < M.scalar (r 10)) :
    ∃ N t, t ≤ 700*(B+3)*(B+3)*(k+1) ∧ RegExec (member r k) M N t ∧
      (∀ i, N.scalar (r i)≤B) ∧ N.scalar (r 18) =
        (if M.scalar (r 11) ∈ positionalDigits (M.scalar (r 10)) k (M.scalar (r 9)) ∧
            M.scalar (r 11) ∉ positionalDigits (M.scalar (r 10)) k (M.scalar (r 12)) then 1 else 0) := by
  let p := M.scalar (r 11) ∈ positionalDigits (M.scalar (r 10)) k (M.scalar (r 9))
  let q := M.scalar (r 11) ∈ positionalDigits (M.scalar (r 10)) k (M.scalar (r 12))
  obtain ⟨P,n,hn,h₁,hP,hfirst,_,_⟩ := RegisterDigitQuery.query_exec (first r) k B M
    (fun i => hB ⟨i.val,by omega⟩) hb
  have hP6 : P.scalar (r 6) = (if p then 1 else 0) := hfirst
  have hPF (i : Fin 20) (hi : 9 ≤ i.val) := first_frame r k h₁ i hi
  let U := P.setScalar (r 16) (P.scalar (r 6))
  have h₂ := RegExec.copy P (r 6) (r 16) (ne r (by decide))
  have hUF (i : Fin 20) (hi : 9 ≤ i.val) (h16 : i≠16) : U.scalar (r i)=M.scalar (r i) := by
    simp [U,h16,hPF i hi]
  have hpB : 1≤B := by have := hB 10; omega
  have hUB (i : Fin 20) : U.scalar (r i)≤B := by
    by_cases he : i=16
    · subst i; simp [U,hP6]; split <;> omega
    rw [show U.scalar (r i)=P.scalar (r i) from set_ne r P he _]
    by_cases hi : i.val < 9
    · exact hP ⟨i.val,by omega⟩
    · rw [hPF i (by omega)]; exact hB i
  have hU10 := hUF 10 (by decide) (by decide)
  have hU11 := hUF 11 (by decide) (by decide)
  have hU12 := hUF 12 (by decide) (by decide)
  obtain ⟨V,m,hm,h₃,hV,hsecond,_,_⟩ := RegisterDigitQuery.query_exec (second r) k B U
    (fun i => hUB ⟨(RegisterClauseStats.secondIndex i).val,by omega⟩)
    (by change 0<U.scalar (r 10); rw [hU10]; exact hb)
  have hV6 : V.scalar (r 6)=(if q then 1 else 0) := by
    change V.scalar (r 6)=(if U.scalar (r 11) ∈ positionalDigits (U.scalar (r 10)) k (U.scalar (r 12)) then 1 else 0) at hsecond
    simpa [q,hU10,hU11,hU12] using hsecond
  have hVF (i : Fin 20) (hi : 9 ≤ i.val) := second_frame r k h₃ i hi
  have hV16 : V.scalar (r 16)=(if p then 1 else 0) := by rw [hVF 16 (by decide)]; simp [U,hP6]
  have hVB (i : Fin 20) : V.scalar (r i)≤B := by
    by_cases hi : i.val < 9
    · have hval := hV ⟨i.val,by omega⟩
      have he : RegisterClauseStats.secondIndex (⟨i.val,by omega⟩ : Fin 12) =
          (⟨i.val,by omega⟩ : Fin 18) := by
        apply Fin.ext
        simp [RegisterClauseStats.secondIndex,show i.val≠9 by omega]
      change V.scalar (r ⟨(RegisterClauseStats.secondIndex ⟨i.val,by omega⟩).val,by omega⟩)≤B at hval
      have he' : (⟨(RegisterClauseStats.secondIndex ⟨i.val,by omega⟩).val,by omega⟩ : Fin 20)=i :=
        Fin.ext (congrArg (Fin.val : Fin 18 → ℕ) he)
      rw [he'] at hval
      exact hval
    · rw [hVF i (by omega)]; exact hUB i
  let N := V.setScalar (r 18) (if p ∧ ¬q then 1 else 0)
  have h₄ : ∃ u≤2*V.scalar (r 18)+4, RegExec (finish r) V N u := by
    by_cases hp : p <;> by_cases hq : q
    · refine ⟨2*V.scalar (r 18)+4,by omega,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finish,RegCmd.evalStraight,hV6,hV16,hp,hq,N]
    · refine ⟨2*V.scalar (r 18)+4,by omega,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finish,RegCmd.evalStraight,hV6,hV16,hp,hq,N,Registers.setScalar_idem]
    · refine ⟨2*V.scalar (r 18)+3,by omega,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finish,RegCmd.evalStraight,hV16,hp,hq,N]
    · refine ⟨2*V.scalar (r 18)+3,by omega,?_⟩
      apply RegCmd.evalStraight_correct
      simp [finish,RegCmd.evalStraight,hV16,hp,hq,N]
  obtain ⟨u,hu,h₄⟩ := h₄
  refine ⟨N,_,?_,RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ h₄)),?_,by simp [N,p,q]⟩
  · have h16 := hPF 16 (by decide)
    have hb16 := hB 16
    have hb18 := hVB 18
    have h6 : P.scalar (r 6)≤1 := by rw [hP6]; split <;> omega
    have ht : (2*P.scalar (r 16)+1)+(5*P.scalar (r 6)+2)+u ≤ 100*(B+3) := by omega
    have ht' := ht.trans ((Nat.le_mul_of_pos_right _ (by omega : 0<B+3)).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0<k+1)))
    rw [show 700*(B+3)*(B+3)*(k+1)=300*(B+3)*(B+3)*(k+1)+
        300*(B+3)*(B+3)*(k+1)+100*(B+3)*(B+3)*(k+1) by ring]
    omega
  · intro i
    by_cases hi : i=18
    · subst i; simp [N]; split <;> omega
    · simpa [N,hi] using hVB i

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetal
