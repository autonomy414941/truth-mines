module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterAddDifference
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterCompareAt
public import TruthMines.Core.Complexity.SubexponentialSAT.PetalsPrefix

/-! Actual insertion of a petal into a separate output family. The
comparison and difference-construction subroutines have disjoint
scratch registers, sharing only explicitly copied source codes. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalAddition

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Comparison 0,...,20, difference insertion 21,...,42, remaining
countdown, target clause size, equality flag/scratch, capacity. -/
abbrev Roles (S : Type) := Fin 48 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 48} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 48} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def compareRoles (r : Roles S) : RegisterCompareAt.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 48 → ℕ) (r.injective h))⟩

def addRoles (r : Roles S) : RegisterAddDifference.Roles S :=
  ⟨fun i => r ⟨21+i.val,by omega⟩,fun i j h => Fin.ext (by
    have hv := congrArg (Fin.val : Fin 48 → ℕ) (r.injective h)
    change 21+i.val = 21+j.val at hv
    omega)⟩

omit [DecidableEq S] in
@[simp] theorem compareRoles_apply (r : Roles S) (i : Fin 21) :
    compareRoles r i=r ⟨i.val,by omega⟩ := rfl

omit [DecidableEq S] in
@[simp] theorem addRoles_apply (r : Roles S) (i : Fin 22) :
    addRoles r i=r ⟨21+i.val,by omega⟩ := rfl

def addPetal (r : Roles S) (dst : A) (k : ℕ) : RegCmd S A :=
  .seq (.copy (r 19) (r 30) (ne r (by decide)))
    (.seq (.copy (r 9) (r 33) (ne r (by decide)))
      (RegisterAddDifference.add (addRoles r) dst k))

omit [DecidableEq S] [DecidableEq A] in
theorem addPetal_writesScalar (r : Roles S) (dst : A) (k : ℕ) (x : S)
    (h : ∀ i : Fin 48, 21 ≤ i.val → i.val<41 → i≠31 → r i≠x) (h42 : r 42≠x) :
    ¬ (addPetal r dst k : RegCmd S A).writesScalar x := by
  have ha := RegisterAddDifference.add_writesScalar (addRoles r) dst k x
    (fun i hi _ h10 _ => h ⟨21+i.val,by omega⟩ (by change 21 ≤ 21+i.val; omega)
      (by change 21+i.val<41; omega) (fun he => h10 (Fin.ext (by
        have hv := congrArg (Fin.val : Fin 48 → ℕ) he
        change 21+i.val=31 at hv; omega)))) h42
  have h30 := h 30 (by decide) (by decide) (by decide)
  have h33 := h 33 (by decide) (by decide) (by decide)
  simp [addPetal,RegCmd.writesScalar,ha,h30,h33]

omit [DecidableEq S] [DecidableEq A] in
theorem addPetal_writesArray (r : Roles S) (dst : A) (k : ℕ) (a : A) (ha : dst≠a) :
    ¬ (addPetal r dst k : RegCmd S A).writesArray a := by
  simp [addPetal,RegCmd.writesArray,RegisterAddDifference.add_writesArray,ha]

theorem addPetal_exec (r : Roles S) (dst : A) (k B m i z : ℕ)
    (F : ClauseFamily (Fin m)) (M : Registers S A) (hF : FamilyBits k F (M.array dst))
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : ∀ j, M.scalar (r j)≤B)
    (hm : M.scalar (r 41)=m) (hb : M.scalar (r 31)=clauseBase m)
    (hi : M.scalar (r 19)=i) (hz : M.scalar (r 9)=z) :
    ∃ N t, t≤RegisterAddDifference.addCost B m k+20*(B+3) ∧ RegExec (addPetal r dst k) M N t ∧
      (∀ j, N.scalar (r j)≤B) ∧ FamilyBits k
        (insert (decodeClause m k i \ decodeClause m k z) F) (N.array dst) := by
  let P := M.setScalar (r 30) i
  let Q := P.setScalar (r 33) z
  have h₁ : RegExec (.copy (r 19) (r 30) (ne r (by decide))) M P
      ((2*M.scalar (r 30)+1)+(5*i+2)) := by simpa [P,hi] using RegExec.copy M (r 19) (r 30) (ne r (by decide))
  have h₂ : RegExec (.copy (r 9) (r 33) (ne r (by decide))) P Q
      ((2*M.scalar (r 33)+1)+(5*z+2)) := by simpa [P,Q,hz] using RegExec.copy P (r 9) (r 33) (ne r (by decide))
  have hQ (j : Fin 48) : Q.scalar (r j)≤B := by
    by_cases h30 : j=30
    · subst j; simp [Q,P]; exact hi ▸ h 19
    by_cases h33 : j=33
    · subst j; simp [Q]; exact hz ▸ h 9
    simpa [Q,P,h30,h33] using h j
  obtain ⟨N,t,ht,h₃,hN,hFN⟩ := RegisterAddDifference.add_exec (addRoles r) dst k B m i z F Q hF hB hmB
    (fun j => hQ ⟨21+j.val,by omega⟩)
    (by change Q.scalar (r 41)=m; simp [Q,P,hm])
    (by change Q.scalar (r 31)=clauseBase m; simp [Q,P,hb])
    (by change Q.scalar (r 30)=i; simp [Q,P])
    (by change Q.scalar (r 33)=z; simp [Q])
  have hh : RegExec (addPetal r dst k) M N (((2*M.scalar (r 30)+1)+(5*i+2))+(((2*M.scalar (r 33)+1)+(5*z+2))+t)) :=
    RegExec.seq h₁ (RegExec.seq h₂ h₃)
  refine ⟨_,_,?_,hh,?_,hFN⟩
  · have h30 := h 30; have h33 := h 33; have h19 := h 19; have h9 := h 9
    omega
  · intro j
    by_cases hj : 21 ≤ j.val ∧ j.val<43
    · let l : Fin 22 := ⟨j.val-21,by omega⟩
      have he : (⟨21+l.val,by omega⟩ : Fin 48)=j := Fin.ext (by dsimp [l]; omega)
      have hh := hN l
      change N.scalar (r ⟨21+l.val,by omega⟩)≤B at hh
      rwa [he] at hh
    · rw [hh.scalar_preserved _ (addPetal_writesScalar r dst k _
        (fun i hi hi' _ => ne r (fun he => by subst i; exact hj ⟨hi,by omega⟩))
        (ne r (fun he => by subst j; exact hj (by decide))))]
      exact h j

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterPetalAddition
