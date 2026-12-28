module

public import TruthMines.Core.Complexity.SubexponentialSAT.ClauseConstruction
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.ForRange

/-! The actual positional code constructor has a reusable membership
callback. The callback is verified in the real register language,
and the constructor performs only bounded unary arithmetic. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseBuild

open FiniteStackTM2.Structured Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Next positive digit, remaining count, base, code, place value,
multiplication scratch, countdown scratch, membership flag. -/
abbrev Roles (S : Type) := Fin 8 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 8} (h : i ≠ j) : r i ≠ r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 8} (h : i ≠ j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def appendDigit (r : Roles S) : RegCmd S A :=
  .seq (mulRegister (r 0) (r 4) (r 5) (r 6) (ne r (by decide)))
    (.seq (.add (r 5) (r 3))
      (.seq (mulRegister (r 2) (r 4) (r 5) (r 6) (ne r (by decide)))
        (.copy (r 5) (r 4) (ne r (by decide)))))

def appendState (r : Roles S) (M : Registers S A) : Registers S A :=
  let P := M.setScalar (r 5) (M.scalar (r 4)*M.scalar (r 0))
  let Q := P.setScalar (r 3) (M.scalar (r 4)*M.scalar (r 0)+M.scalar (r 3))
  let U := Q.setScalar (r 5) (M.scalar (r 4)*M.scalar (r 2))
  U.setScalar (r 4) (M.scalar (r 4)*M.scalar (r 2))

def appendIf (r : Roles S) : RegCmd S A := .ifNonzero (r 7) (appendDigit r) .skip
def appendIfState (r : Roles S) (M : Registers S A) : Registers S A :=
  if 0 < M.scalar (r 7) then appendState r M else M

omit [DecidableEq S] [DecidableEq A] in
theorem appendIf_writesScalar (r : Roles S) (x : S)
    (h3 : r 3 ≠ x) (h4 : r 4 ≠ x) (h5 : r 5 ≠ x) (h6 : r 6 ≠ x) :
    ¬ (appendIf r : RegCmd S A).writesScalar x := by
  simp [appendIf,appendDigit,mulRegister,mulLoop,RegCmd.writesScalar,h3,h4,h5,h6]

omit [DecidableEq S] [DecidableEq A] in
theorem appendIf_writesArray (r : Roles S) (a : A) :
    ¬ (appendIf r : RegCmd S A).writesArray a := by
  simp [appendIf,appendDigit,mulRegister,mulLoop,RegCmd.writesArray]

theorem appendDigit_exec (r : Roles S) (B : ℕ) (M : Registers S A)
    (hB : ∀ i, M.scalar (r i) ≤ B) (hzero : M.scalar (r 6)=0)
    (hcode : M.scalar (r 4)*M.scalar (r 0)+M.scalar (r 3) ≤ B)
    (hpow : M.scalar (r 4)*M.scalar (r 2) ≤ B) :
    ∃ t ≤ 100*(B+3)*(B+3), RegExec (appendDigit r) M (appendState r M) t := by
  let P := M.setScalar (r 5) (M.scalar (r 4)*M.scalar (r 0))
  let Q := P.setScalar (r 3) (M.scalar (r 4)*M.scalar (r 0)+M.scalar (r 3))
  let U := Q.setScalar (r 5) (M.scalar (r 4)*M.scalar (r 2))
  let N := U.setScalar (r 4) (M.scalar (r 4)*M.scalar (r 2))
  have h₁ := mulRegister_exec M (r 0) (r 4) (r 5) (r 6)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) hzero
  have h₂ := RegExec.add P (r 5) (r 3)
  have h₂' : RegExec (.add (r 5) (r 3)) P Q (7*(M.scalar (r 4)*M.scalar (r 0))+3) := by
    simpa [P,Q] using h₂
  have h₃ := mulRegister_exec Q (r 2) (r 4) (r 5) (r 6)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (by simp [Q,P,hzero])
  have h₃' : RegExec (mulRegister (r 2) (r 4) (r 5) (r 6) (ne r (by decide))) Q U
      ((5*M.scalar (r 4)+3)+(2*(M.scalar (r 4)*M.scalar (r 0))+1)+
      ((7*M.scalar (r 2)+5)*M.scalar (r 4)+1)) := by
    simpa [Q,P,U] using h₃
  have h₄ := RegExec.copy U (r 5) (r 4) (ne r (by decide))
  have h₄' : RegExec (.copy (r 5) (r 4) (ne r (by decide))) U N
      ((2*M.scalar (r 4)+1)+(5*(M.scalar (r 4)*M.scalar (r 2))+2)) := by
    simpa [U,Q,P,N] using h₄
  have hh : RegExec (appendDigit r) M N _ := RegExec.seq h₁ (RegExec.seq h₂' (RegExec.seq h₃' h₄'))
  refine ⟨_,?_ ,hh⟩
  have h0 := hB 0; have h2 := hB 2; have h4 := hB 4; have h5 := hB 5
  have hprod : (7*M.scalar (r 0)+5)*M.scalar (r 4) ≤ 12*(B+3)*(B+3) := by
    exact Nat.mul_le_mul (by omega) (by omega)
  have hprod' : (7*M.scalar (r 2)+5)*M.scalar (r 4) ≤ 12*(B+3)*(B+3) := by
    exact Nat.mul_le_mul (by omega) (by omega)
  have hrest : (5*M.scalar (r 4)+3)+(2*M.scalar (r 5)+1)+1+
      (7*(M.scalar (r 4)*M.scalar (r 0))+3)+(5*M.scalar (r 4)+3)+
      (2*(M.scalar (r 4)*M.scalar (r 0))+1)+1+
      ((2*M.scalar (r 4)+1)+(5*(M.scalar (r 4)*M.scalar (r 2))+2)) ≤ 76*(B+3) := by omega
  have hrest' := hrest.trans (Nat.le_mul_of_pos_right _ (by omega : 0<B+3))
  rw [show 100*(B+3)*(B+3)=12*(B+3)*(B+3)+12*(B+3)*(B+3)+76*(B+3)*(B+3) by ring]
  omega

/-- The conditional append is performed only for a genuine member,
so the positional place value never exceeds the fixed-width bound. -/
theorem appendIf_exec (r : Roles S) (B : ℕ) (M : Registers S A)
    (hB : ∀ i, M.scalar (r i) ≤ B) (hzero : M.scalar (r 6)=0)
    (hcode : 0<M.scalar (r 7) → M.scalar (r 4)*M.scalar (r 0)+M.scalar (r 3) ≤ B)
    (hpow : 0<M.scalar (r 7) → M.scalar (r 4)*M.scalar (r 2) ≤ B) :
    ∃ t ≤ 101*(B+3)*(B+3), RegExec (appendIf r) M (appendIfState r M) t := by
  by_cases hp : 0<M.scalar (r 7)
  · obtain ⟨t,ht,h⟩ := appendDigit_exec r B M hB hzero (hcode hp) (hpow hp)
    refine ⟨1+t,?_,by simpa [appendIf,appendIfState,hp] using
      (RegExec.ifTrue (q := (.skip : RegCmd S A)) hp h)⟩
    have hpos : 0<(B+3)*(B+3) := by positivity
    rw [show 101*(B+3)*(B+3)=100*(B+3)*(B+3)+(B+3)*(B+3) by ring]
    omega
  · have hq : M.scalar (r 7)=0 := by omega
    refine ⟨2,?_,by simpa [appendIf,appendIfState,hp] using
      (RegExec.ifFalse (p := (appendDigit r : RegCmd S A)) hq (RegExec.skip M))⟩
    exact (by omega : 2≤101*(B+3)).trans (Nat.le_mul_of_pos_right _ (by omega))

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterClauseBuild
