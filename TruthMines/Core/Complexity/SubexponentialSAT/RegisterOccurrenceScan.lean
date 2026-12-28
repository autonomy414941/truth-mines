module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterOccurrenceSearch

/-! Complete scan of the occurrence table, preserving every input
record and deciding exact membership of the requested dense literal
in the requested input clause. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterOccurrenceSearch

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def foundPrefix (a : Arrays A) (M : Registers S A) (j q n : ℕ) : Prop :=
  ∃ i<n, valueAt a M 2 i=j ∧ signedDigit a M i=q

instance (a : Arrays A) (M : Registers S A) (j q n : ℕ) : Decidable (foundPrefix a M j q n) :=
  decidable_of_iff (∃ i : Fin n, valueAt a M 2 i.val=j ∧ signedDigit a M i.val=q)
    (by constructor
        · rintro ⟨i,h⟩; exact ⟨i.val,i.isLt,h⟩
        · rintro ⟨i,hi,h⟩; exact ⟨⟨i,hi⟩,h⟩)

omit [DecidableEq S] [DecidableEq A] in
@[simp] theorem foundPrefix_zero (a : Arrays A) (M : Registers S A) (j q : ℕ) :
    ¬foundPrefix a M j q 0 := by simp [foundPrefix]

omit [DecidableEq S] [DecidableEq A] in
theorem foundPrefix_succ (a : Arrays A) (M : Registers S A) (j q n : ℕ) :
    foundPrefix a M j q (n+1) ↔ foundPrefix a M j q n ∨
      (valueAt a M 2 n=j ∧ signedDigit a M n=q) := by
  constructor
  · rintro ⟨i,hi,h⟩
    by_cases he : i=n
    · subst i; exact Or.inr h
    · exact Or.inl ⟨i,by omega,h⟩
  · rintro (⟨i,hi,h⟩|h)
    · exact ⟨i,by omega,h⟩
    · exact ⟨n,by omega,h⟩

omit [DecidableEq S] [DecidableEq A] in
theorem foundPrefix_congr (a : Arrays A) {M N : Registers S A} (he : ∀ x, N.array x=M.array x)
    (j q n : ℕ) : foundPrefix a N j q n ↔ foundPrefix a M j q n := by
  simp [foundPrefix,signedDigit,valueAt,he]

def scan (r : Roles S) (a : Arrays A) : RegCmd S A := forRange (r 2) (r 3) (step r a)

structure ScanData (r : Roles S) (a : Arrays A) (M M₀ : Registers S A)
    (B j q i : ℕ) : Prop where
  data : Data r a M B
  arrays : ∀ x, M.array x=M₀.array x
  clause : M.scalar (r 0)=j
  query : M.scalar (r 1)=q
  found : M.scalar (r 11)=(if foundPrefix a M₀ j q i then 1 else 0)

private theorem step_frame (r : Roles S) (a : Arrays A) {M N : Registers S A} {t : ℕ}
    (h : RegExec (step r a) M N t) (j : Fin 12) (hj : j.val<4) : N.scalar (r j)=M.scalar (r j) := by
  apply h.scalar_preserved
  apply step_writesScalar
  all_goals
    apply ne r
    intro he
    have hv := congrArg Fin.val he
    omega

/-- Actual indexed scan with a linear number of bounded record tests. -/
theorem scan_exec (r : Roles S) (a : Arrays A) (B j q : ℕ) (M : Registers S A)
    (h : Data r a M B) (hB : 1 ≤ B) (hj : M.scalar (r 0)=j) (hq : M.scalar (r 1)=q)
    (hi : M.scalar (r 2)=0) (hr : M.scalar (r 3)=(M.array (a 0)).length) (hf : M.scalar (r 11)=0) :
    ∃ N t, t ≤ (500*(B+3)+3)*(M.array (a 0)).length+1 ∧ RegExec (scan r a) M N t ∧
      Data r a N B ∧ (∀ x, N.array x=M.array x) ∧ N.scalar (r 0)=j ∧ N.scalar (r 1)=q ∧
      N.scalar (r 11)=(if foundPrefix a M j q (M.array (a 0)).length then 1 else 0) := by
  let m := (M.array (a 0)).length
  let P := fun (i : ℕ) (N : Registers S A) => ScanData r a N M B j q i
  have hmB : m ≤ B := h.layout.length_bound
  have hbody : ∀ i<m, ∀ V : Registers S A, V.scalar (r 2)=i → V.scalar (r 3)=m-i →
      P i V → ∃ N t, t ≤ 500*(B+3) ∧ RegExec (step r a) V N t ∧
        P (i+1) ((N.setScalar (r 2) (i+1)).setScalar (r 3) (m-(i+1))) := by
    intro i hi V hi' hr' hP
    obtain ⟨N,t,ht,hN,hD,hfound⟩ := step_exec r a B V hP.data hB
      (by rw [hi',hP.arrays]; exact hi)
    have ha (x : A) := (hN.array_preserved x (step_writesArray r a x)).trans (hP.arrays x)
    have hNj := (step_frame r a hN 0 (by decide)).trans hP.clause
    have hNq := (step_frame r a hN 1 (by decide)).trans hP.query
    have hfound' : N.scalar (r 11)=(if foundPrefix a M j q (i+1) then 1 else 0) := by
      rw [hi',hP.clause,hP.query,hP.found] at hfound
      have hcl : valueAt a V 2 i=valueAt a M 2 i := by simp [valueAt,hP.arrays]
      have hd : signedDigit a V i=signedDigit a M i := by simp [signedDigit,valueAt,hP.arrays]
      rw [hcl,hd] at hfound
      rw [hfound]
      have he := foundPrefix_succ a M j q i
      by_cases hp : valueAt a M 2 i=j ∧ signedDigit a M i=q <;>
        by_cases hf : foundPrefix a M j q i <;> simp [he,hp,hf]
    let U := (N.setScalar (r 2) (i+1)).setScalar (r 3) (m-(i+1))
    have hU (j : Fin 12) (h2 : j≠2) (h3 : j≠3) :
        U.scalar (r j)=N.scalar (r j) := by
      exact (Registers.scalar_set_ne _ (ne r h3) _).trans (Registers.scalar_set_ne _ (ne r h2) _)
    refine ⟨N,t,ht,hN,?_⟩
    change ScanData r a U M B j q (i+1)
    constructor
    · refine ⟨hD.layout.congr (fun _ => rfl),?_,?_,?_⟩
      · intro j
        by_cases h2 : j=2
        · subst j
          rw [show U.scalar (r 2)=i+1 by simp [U,Registers.scalar_set_ne _ (ne r (by decide : (2:Fin 12)≠3))]]
          omega
        by_cases h3 : j=3
        · subst j; simp [U]; omega
        rw [hU j h2 h3]; exact hD.bound j
      · exact (hU 10 (by decide) (by decide)).trans hD.scratch
      · exact (hU 11 (by decide) (by decide)).trans_le hD.found
    · exact ha
    · exact (hU 0 (by decide) (by decide)).trans hNj
    · exact (hU 1 (by decide) (by decide)).trans hNq
    · simpa [U,Registers.scalar_set_ne _ (ne r (by decide : (11:Fin 12)≠2)),
        Registers.scalar_set_ne _ (ne r (by decide : (11:Fin 12)≠3))] using hfound'
  have h2 : ¬(step r a : RegCmd S A).writesScalar (r 2) := by
    apply step_writesScalar <;> exact ne r (by decide)
  have h3 : ¬(step r a : RegCmd S A).writesScalar (r 3) := by
    apply step_writesScalar <;> exact ne r (by decide)
  obtain ⟨N,t,ht,hN,_,_,hP⟩ := forRange_exec (r 2) (r 3) (ne r (by decide))
    (step r a) m _ P h2 h3 hbody M 0 (by omega) hi (by simpa) ⟨h,fun _ => rfl,hj,hq,by simpa using hf⟩
  exact ⟨N,t,by simpa using ht,hN,hP.data,hP.arrays,hP.clause,hP.query,hP.found⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterOccurrenceSearch
