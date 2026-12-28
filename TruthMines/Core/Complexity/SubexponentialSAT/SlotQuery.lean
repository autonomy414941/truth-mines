module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedDigits
public import TruthMines.Core.Complexity.SubexponentialSAT.IncidenceSlots

/-! Decide the exact active rectangular incidence slot using the
actual family bitset and the fixed-width digit membership program.
Every read and arithmetic step is explicit. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.SlotQuery

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary Sparsification

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 12 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 12} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

def digitRoles (r : Roles S) : BoundedDigits.Roles S :=
  ⟨fun i => r ⟨6+i.val,by omega⟩,fun i j h => Fin.ext (by
    have he := congrArg (fun z : Fin 12 => z.val) (r.injective h)
    change 6+i.val=6+j.val at he
    omega)⟩

omit [DecidableEq S] in
@[simp] theorem digitRoles_apply (r : Roles S) (i : Fin 6) : digitRoles r i=r ⟨6+i.val,by omega⟩ := rfl

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 12} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

-- slot, literal count, code, literal, one, occupied; digit quotient/base/query/found/digit/flag
def prepare (r : Roles S) (family : A) : BoundedLanguage.Cmd S A :=
  .seq (.assign .div (r 2) (r 0) (r 1))
    (.seq (.assign .mod (r 3) (r 0) (r 1))
      (.seq (.get family (r 2) (r 5) (ne r (by decide)))
        (.seq (.copy (r 2) (r 6) (ne r (by decide)))
          (.seq (.assign .add (r 8) (r 3) (r 4)) (.const (r 9) 0)))))

def query (r : Roles S) (family : A) (k : ℕ) : BoundedLanguage.Cmd S A :=
  .seq (prepare r family) (.seq (BoundedDigits.steps (digitRoles r) k)
    (.ifNonzero (r 5) .skip (.const (r 9) 0)))

structure Data (r : Roles S) (family : A) (M : Registers S A) (B m k : ℕ) (F : ClauseFamily (Fin m)) : Prop where
  bounded : Bounded B M
  family : FamilyBits k F (M.array family)
  literals : M.scalar (r 1)=m
  base : M.scalar (r 7)=clauseBase m
  one : M.scalar (r 4)=1

omit [DecidableEq S] [DecidableEq A] in
theorem query_writesScalar (r : Roles S) (family : A) (k : ℕ) (x : S)
    (h2 : r 2≠x) (h3 : r 3≠x) (h5 : r 5≠x) (h6 : r 6≠x)
    (h8 : r 8≠x) (h9 : r 9≠x) (h10 : r 10≠x) (h11 : r 11≠x) :
    ¬(query r family k).writesScalar x := by
  have hh := BoundedDigits.steps_writesScalar (A:=A) (digitRoles r) k x h6 h9 h10 h11
  simp [query,prepare,BoundedLanguage.Cmd.writesScalar,h2,h3,h5,h6,h8,h9,hh]

omit [DecidableEq S] [DecidableEq A] in
theorem query_writesArray (r : Roles S) (family a : A) (k : ℕ) :
    ¬(query r family k).writesArray a := by
  simp [query,prepare,BoundedLanguage.Cmd.writesArray,BoundedDigits.steps_writesArray]

theorem prepare_exec (r : Roles S) (family : A) (M : Registers S A) (B m k i : ℕ) (hm : 0 < m)
    (F : ClauseFamily (Fin m)) (hi : i < (clauseBase m)^k*m) (hI : M.scalar (r 0)=i)
    (h : Data r family M B m k F) :
    ∃ N, BoundedLanguage.Exec B (prepare r family) M N 6 ∧ Data r family N B m k F ∧
      BoundedDigits.Data (digitRoles r) N B (clauseBase m) (i%m+1) (i/m) false ∧
      N.scalar (r 2)=i/m ∧ N.scalar (r 3)=i%m ∧
      N.scalar (r 5)=(if i/m∈familyCodes k F then 1 else 0) := by
  let c := i/m
  let l := i%m
  let f := if c∈familyCodes k F then 1 else 0
  let P₁ := M.setScalar (r 2) c
  let P₂ := P₁.setScalar (r 3) l
  let P₃ := P₂.setScalar (r 5) f
  let P₄ := P₃.setScalar (r 6) c
  let P₅ := P₄.setScalar (r 8) (l+1)
  let N := P₅.setScalar (r 9) 0
  have hc : c < (clauseBase m)^k := (Nat.div_lt_iff_lt_mul hm).mpr hi
  have hl : l < m := Nat.mod_lt _ hm
  have hB : m+2 ≤ B := by have hh := h.bounded.scalar (r 7); rw [h.base] at hh; exact hh
  have hcb : c ≤ B := (Nat.div_le_self _ _).trans (hI ▸ h.bounded.scalar (r 0))
  have hP₁ : Bounded B P₁ := h.bounded.setScalar _ _ hcb
  have hP₂ : Bounded B P₂ := hP₁.setScalar _ _ (by omega)
  have hP₃ : Bounded B P₃ := hP₂.setScalar _ _ (by dsimp [f]; split <;> omega)
  have hP₄ : Bounded B P₄ := hP₃.setScalar _ _ hcb
  have hP₅ : Bounded B P₅ := hP₄.setScalar _ _ (by omega)
  have hN : Bounded B N := hP₅.setScalar _ _ (by omega)
  have hc' : c < (M.array family).length := by rwa [h.family.length]
  have hval : (M.array family)[c]'hc'=f := by
    simpa [f,List.getElem?_eq_getElem hc'] using h.family.value c hc'
  have h₁ : BoundedLanguage.Exec B (.assign .div (r 2) (r 0) (r 1)) M P₁ 1 := by
    simpa [P₁,c,Op.eval,hI,h.literals] using BoundedLanguage.Exec.assign M .div (r 2) (r 0) (r 1) h.bounded
  have h₂ : BoundedLanguage.Exec B (.assign .mod (r 3) (r 0) (r 1)) P₁ P₂ 1 := by
    simpa [P₁,P₂,l,Op.eval,hI,h.literals] using BoundedLanguage.Exec.assign P₁ .mod (r 3) (r 0) (r 1) hP₁
  have hc'' : P₂.scalar (r 2) < (P₂.array family).length := by simpa [P₁,P₂] using hc'
  have h₃ : BoundedLanguage.Exec B (.get family (r 2) (r 5) (ne r (by decide))) P₂ P₃ 1 := by
    simpa [P₁,P₂,P₃,hval] using BoundedLanguage.Exec.get P₂ family (r 2) (r 5) (ne r (by decide)) hP₂ hc''
  have h₄ : BoundedLanguage.Exec B (.copy (r 2) (r 6) (ne r (by decide))) P₃ P₄ 1 := by
    simpa [P₁,P₂,P₃,P₄] using BoundedLanguage.Exec.copy P₃ (r 2) (r 6) (ne r (by decide)) hP₃
  have h₅ : BoundedLanguage.Exec B (.assign .add (r 8) (r 3) (r 4)) P₄ P₅ 1 := by
    simpa [P₁,P₂,P₃,P₄,P₅,Op.eval,h.one] using BoundedLanguage.Exec.assign P₄ .add (r 8) (r 3) (r 4) hP₄
  have h₆ := BoundedLanguage.Exec.const P₅ (r 9) 0 hP₅ (by omega)
  refine ⟨N,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ (BoundedLanguage.Exec.seq h₃
    (BoundedLanguage.Exec.seq h₄ (BoundedLanguage.Exec.seq h₅ h₆)))),⟨hN,h.family,?_,?_,?_⟩,
    ⟨hN,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> simp [N,P₅,P₄,P₃,P₂,P₁,c,l,f,h.literals,h.base,h.one]

theorem query_exec (r : Roles S) (family : A) (M : Registers S A) (B m k i : ℕ) (hm : 0 < m)
    (F : ClauseFamily (Fin m)) (hi : i < (clauseBase m)^k*m) (hI : M.scalar (r 0)=i)
    (h : Data r family M B m k F) :
    ∃ N, BoundedLanguage.Exec B (query r family k) M N (5*k+9) ∧
      Data r family N B m k F ∧ N.scalar (r 9)=slotBit k F i ∧
      N.scalar (r 2)=i/m ∧ N.scalar (r 3)=i%m := by
  obtain ⟨P,h₁,hP,hPD,hc,hl,hf⟩ := prepare_exec r family M B m k i hm F hi hI h
  have hB : 1 ≤ B := h.one ▸ h.bounded.scalar (r 4)
  obtain ⟨U,h₂,hUb,hmk⟩ := BoundedDigits.steps_exec (digitRoles r) P B (clauseBase m) (i%m+1) (i/m) k hB false hPD
  have hmk' : U.scalar (r 9)=(if i%m+1∈positionalDigits (clauseBase m) k (i/m) then 1 else 0) := by
    simpa [Bool.toNat] using hmk
  have hs (x : Fin 12) (h6 : x≠6) (h9 : x≠9) (h10 : x≠10) (h11 : x≠11) :
      U.scalar (r x)=P.scalar (r x) :=
    h₂.scalar_preserved _ (BoundedDigits.steps_writesScalar _ _ _ (ne r h6.symm) (ne r h9.symm)
      (ne r h10.symm) (ne r h11.symm))
  have ha (a : A) : U.array a=P.array a := h₂.array_preserved _ (BoundedDigits.steps_writesArray _ _ _)
  have hU : Data r family U B m k F := ⟨hUb,by simpa [ha] using hP.family,
    (hs 1 (by decide) (by decide) (by decide) (by decide)).trans hP.literals,
    (hs 7 (by decide) (by decide) (by decide) (by decide)).trans hP.base,
    (hs 4 (by decide) (by decide) (by decide) (by decide)).trans hP.one⟩
  have hf' : U.scalar (r 5)=(if i/m∈familyCodes k F then 1 else 0) :=
    (hs 5 (by decide) (by decide) (by decide) (by decide)).trans hf
  have hc' := (hs 2 (by decide) (by decide) (by decide) (by decide)).trans hc
  have hl' := (hs 3 (by decide) (by decide) (by decide) (by decide)).trans hl
  have heq : 6+((5*k+1)+2)=5*k+9 := by omega
  by_cases he : i/m∈familyCodes k F
  · have hf1 : 0 < U.scalar (r 5) := by simp [hf',he]
    exact ⟨U,heq ▸ BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂
      (BoundedLanguage.Exec.ifTrue hf1 (BoundedLanguage.Exec.skip U))),hU,by simpa [slotBit,he] using hmk',hc',hl'⟩
  · let N := U.setScalar (r 9) 0
    have hf0 : U.scalar (r 5)=0 := by simp [hf',he]
    have h₃ : BoundedLanguage.Exec B (.ifNonzero (r 5) .skip (.const (r 9) 0)) U N 2 :=
      BoundedLanguage.Exec.ifFalse hf0 (BoundedLanguage.Exec.const U (r 9) 0 hUb (by omega))
    exact ⟨N,heq ▸ BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃),
      ⟨hUb.setScalar _ _ (by omega),hU.family,by simp [N,hU.literals],by simp [N,hU.base],by simp [N,hU.one]⟩,
      by simp [N,slotBit,he],by simp [N,hc'],by simp [N,hl']⟩

end TruthMines.Core.Complexity.SubexponentialSAT.SlotQuery
