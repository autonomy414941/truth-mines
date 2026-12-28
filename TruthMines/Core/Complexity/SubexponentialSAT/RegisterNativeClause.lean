module

public import TruthMines.Core.Complexity.SubexponentialSAT.NativeRecords

/-! Actual membership test with reset, using the indexed occurrence
scan. The target clause, digit, and occurrence length are not
modified; all arrays are read-only. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterNativeClause

open FiniteStackTM2.Structured RegisterOccurrenceSearch CookLevin Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 19 ↪ S
abbrev Arrays (A : Type) := RegisterOccurrenceSearch.Arrays A

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 19} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 19} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def searchRoles (r : Roles S) : RegisterOccurrenceSearch.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 19 → ℕ) (r.injective h))⟩

def buildIndex : Fin 8 ↪ Fin 19 :=
  ⟨fun i => if i=0 then 1 else if i=1 then 12 else if i=2 then 13 else
    if i=3 then 14 else if i=4 then 15 else if i=5 then 16 else if i=6 then 17 else 11,
    by intro i j; fin_cases i <;> fin_cases j <;> decide⟩

def buildRoles (r : Roles S) : RegisterClauseBuild.Roles S := buildIndex.trans r

omit [DecidableEq S] in
@[simp] theorem buildRoles_apply (r : Roles S) (i : Fin 8) :
    buildRoles r i=r (buildIndex i) := rfl

omit [DecidableEq S] in
@[simp] theorem searchRoles_apply (r : Roles S) (i : Fin 12) :
    searchRoles r i=r ⟨i.val,by omega⟩ := rfl

def prepare (r : Roles S) : RegCmd S A :=
  .seq (.clear (r 2)) (.seq (.copy (r 18) (r 3) (ne r (by decide)))
    (.seq (.clear (r 10)) (.clear (r 11))))

def member (r : Roles S) (a : Arrays A) : RegCmd S A :=
  .seq (prepare r) (RegisterOccurrenceSearch.scan (searchRoles r) a)

omit [DecidableEq S] [DecidableEq A] in
theorem member_writesScalar (r : Roles S) (a : Arrays A) (x : S)
    (h : ∀ i : Fin 19, 2 ≤ i.val → i.val < 12 → r i≠x) :
    ¬ (member r a : RegCmd S A).writesScalar x := by
  have h2 := h 2 (by decide) (by decide); have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide); have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide); have h7 := h 7 (by decide) (by decide)
  have h8 := h 8 (by decide) (by decide); have h9 := h 9 (by decide) (by decide)
  have h10 := h 10 (by decide) (by decide); have h11 := h 11 (by decide) (by decide)
  have hn := RegisterOccurrenceSearch.step_writesScalar (searchRoles r) a x
    h4 h5 h6 h7 h8 h9 h10 h11
  simp [member,prepare,RegisterOccurrenceSearch.scan,forRange,RegCmd.writesScalar,hn,h2,h3,h10,h11]

omit [DecidableEq S] [DecidableEq A] in
theorem member_writesArray (r : Roles S) (a : Arrays A) (x : A) :
    ¬ (member r a : RegCmd S A).writesArray x := by
  simp [member,prepare,RegisterOccurrenceSearch.scan,forRange,RegCmd.writesArray,
    RegisterOccurrenceSearch.step_writesArray]

/-- The actual membership test sets one Boolean register and preserves
the full occurrence table. No nontrivial computation is assumed as a
unit-cost instruction. -/
theorem member_exec (r : Roles S) (a : Arrays A) (B : ℕ) (M : Registers S A)
    (h : RegisterOccurrenceSearch.Layout a M B) (hB : ∀ i, M.scalar (r i)≤B)
    (hb : 1 ≤ B) (hlen : M.scalar (r 18)=(M.array (a 0)).length) :
    ∃ N t, t ≤ 30*(B+3)+(500*(B+3)+3)*B+1 ∧ RegExec (member r a) M N t ∧
      (∀ i, N.scalar (r i)≤B) ∧ (∀ x, N.array x=M.array x) ∧
      N.scalar (r 11)=(if foundPrefix a M (M.scalar (r 0)) (M.scalar (r 1))
        (M.array (a 0)).length then 1 else 0) := by
  let P := (((M.setScalar (r 2) 0).setScalar (r 3) (M.scalar (r 18))).setScalar (r 10) 0).setScalar (r 11) 0
  let t := (2*M.scalar (r 2)+1)+(((2*M.scalar (r 3)+1)+(5*M.scalar (r 18)+2))+
    ((2*M.scalar (r 10)+1)+(2*M.scalar (r 11)+1)))
  have h₁ : RegExec (prepare r) M P t := by
    apply RegCmd.evalStraight_correct
    simp [prepare,RegCmd.evalStraight,P,t]
  have hPb (i : Fin 19) : P.scalar (r i)≤B := by
    by_cases h2 : i=2
    · subst i; simp [P]
    by_cases h3 : i=3
    · subst i; simpa [P] using hB 18
    by_cases h10 : i=10
    · subst i; simp [P]
    by_cases h11 : i=11
    · subst i; simp [P]
    simpa [P,h2,h3,h10,h11] using hB i
  have hP : RegisterOccurrenceSearch.Data (searchRoles r) a P B :=
    ⟨h.congr (fun _ => rfl),fun i => hPb ⟨i.val,by omega⟩,by simp [P],by simp [P]⟩
  obtain ⟨N,u,hu,h₂,hN,ha,_,_,hf⟩ := RegisterOccurrenceSearch.scan_exec (searchRoles r) a B
    (M.scalar (r 0)) (M.scalar (r 1)) P hP hb (by simp [P]) (by simp [P])
    (by simp [P]) (by simp [P,hlen]) (by simp [P])
  have hh : RegExec (member r a) M N (t+u) := RegExec.seq h₁ h₂
  have he : foundPrefix a P (M.scalar (r 0)) (M.scalar (r 1)) (P.array (a 0)).length ↔
      foundPrefix a M (M.scalar (r 0)) (M.scalar (r 1)) (M.array (a 0)).length :=
    foundPrefix_congr a (fun _ => rfl) _ _ _
  have hf' : N.scalar (r 11)=(if foundPrefix a M (M.scalar (r 0)) (M.scalar (r 1))
      (M.array (a 0)).length then 1 else 0) := by
    by_cases hp : foundPrefix a M (M.scalar (r 0)) (M.scalar (r 1)) (M.array (a 0)).length
    · have hP' := he.mpr hp
      simp only [searchRoles_apply,ite_eq_left hP'] at hf
      change N.scalar (r 11)=1 at hf
      simpa only [ite_eq_left hp] using hf
    · have hP' := fun h => hp (he.mp h)
      simp only [searchRoles_apply,ite_eq_right hP'] at hf
      change N.scalar (r 11)=0 at hf
      simpa only [ite_eq_right hp] using hf
  refine ⟨N,t+u,?_,hh,?_,ha,hf'⟩
  · have h2 := hB 2; have h3 := hB 3; have h10 := hB 10; have h11 := hB 11; have h18 := hB 18
    have ht : t≤30*(B+3) := by dsimp [t]; omega
    have hu' := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.length_bound) _)
    exact (Nat.add_le_add ht hu').trans_eq (by ring)
  · intro i
    by_cases hi : i.val<12
    · exact hN.bound ⟨i.val,hi⟩
    · rw [hh.scalar_preserved _ (member_writesScalar r a _ (fun j hj hj' => ne r
        (fun he => by have hv := congrArg Fin.val he; omega)))]
      exact hB i

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterNativeClause
