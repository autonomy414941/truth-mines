module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLoops

/-! Copy a shorter bounded binary word into a preallocated vector.
Only the copied prefix is used in its group; the untouched suffix
remains bounded and is masked out. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.PrefixCopy

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 4 ↪ S
-- index, remaining, scratch cell, one

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 4} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 4} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def step (r : Roles S) (src dst : A) : BoundedLanguage.Cmd S A :=
  .seq (.get src (r 0) (r 2) (ne r (by decide))) (.put dst (r 0) (r 2) (ne r (by decide)))

structure Data (r : Roles S) (src dst : A) (M : Registers S A) (B i n : ℕ) (xs : List ℕ) : Prop where
  bounded : Bounded B M
  source : M.array src=xs
  length : (M.array dst).length=n
  sourceBound : ∀ x∈xs,x≤1
  destBound : ∀ x∈M.array dst,x≤1
  values : ∀ j < i,j < xs.length→(M.array dst)[j]?.getD 0=xs[j]?.getD 0
  one : M.scalar (r 3)=1

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (src dst : A) (x : S) (h : r 2≠x) :
    ¬(step r src dst).writesScalar x := by simp [step,BoundedLanguage.Cmd.writesScalar,h]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (src dst a : A) (h : dst≠a) :
    ¬(step r src dst).writesArray a := by simp [step,BoundedLanguage.Cmd.writesArray,h]

theorem step_exec (r : Roles S) (src dst : A) (hne : src≠dst) (B i n : ℕ) (xs : List ℕ)
    (hN : xs.length≤n) (hi : i < xs.length) (M : Registers S A) (hI : M.scalar (r 0)=i)
    (h : Data r src dst M B i n xs) :
    ∃ N,BoundedLanguage.Exec B (step r src dst) M N 2 ∧ Data r src dst N B (i+1) n xs := by
  let v := xs[i]'hi
  let P := M.setScalar (r 2) v
  let N := P.setArray dst ((M.array dst).set i v)
  have hiS : i < (M.array src).length := by rwa [h.source]
  have hiD : i < (M.array dst).length := by rw [h.length]; omega
  have hv : (M.array src)[i]'hiS=v := by simp [h.source,v]
  have hV := h.sourceBound v (List.getElem_mem hi)
  have hB1 : 1≤B := h.one ▸ h.bounded.scalar (r 3)
  have hP : Bounded B P := h.bounded.setScalar _ _ (hV.trans hB1)
  have hi' : M.scalar (r 0) < (M.array src).length := by rwa [hI]
  have h₁ : BoundedLanguage.Exec B (.get src (r 0) (r 2) (ne r (by decide))) M P 1 := by
    simpa only [P,hI,hv] using BoundedLanguage.Exec.get M src (r 0) (r 2) (ne r (by decide)) h.bounded hi'
  have hi'' : P.scalar (r 0) < (P.array dst).length := by simpa [P,hI] using hiD
  have h₂ : BoundedLanguage.Exec B (.put dst (r 0) (r 2) (ne r (by decide))) P N 1 := by
    simpa [N,P,hI] using BoundedLanguage.Exec.put P dst (r 0) (r 2) (ne r (by decide)) hP hi''
  refine ⟨N,BoundedLanguage.Exec.seq h₁ h₂,⟨hP.setCell _ _ _ (hV.trans hB1),?_,?_,h.sourceBound,?_,?_,?_⟩⟩
  · simp [N,P,Registers.array_set_ne _ hne,h.source]
  · simp [N,h.length]
  · intro x hx
    have hx' : x∈(M.array dst).set i v := by simpa [N] using hx
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hx'
    rw [List.getElem_set] at he
    split at he
    · rw [← he]; exact hV
    · rw [← he]; exact h.destBound _ (List.getElem_mem _)
  · intro j hj hjx
    have hjD : j < (M.array dst).length := by rw [h.length]; omega
    have hj' : j < ((M.array dst).set i v).length := by simpa using hjD
    rw [show N.array dst=(M.array dst).set i v by simp [N],
      List.getElem?_eq_getElem hj',Option.getD_some,List.getElem_set]
    by_cases he : j=i
    · subst j; simp [v,List.getElem?_eq_getElem hi]
    · simp only [Ne.symm he,ite_false]
      simpa [List.getElem?_eq_getElem hjD] using h.values j (by omega) hjx
  · simp [N,P,h.one]

def loop (r : Roles S) (src dst : A) : BoundedLanguage.Cmd S A :=
  BoundedLanguage.forRange (r 0) (r 1) (r 3) (step r src dst)

theorem loop_exec (r : Roles S) (src dst : A) (hne : src≠dst) (B n : ℕ) (xs : List ℕ)
    (hN : xs.length≤n) (M : Registers S A) (hI : M.scalar (r 0)=0) (hR : M.scalar (r 1)=xs.length)
    (h : Data r src dst M B 0 n xs) :
    ∃ N t,t≤5*xs.length+1 ∧ BoundedLanguage.Exec B (loop r src dst) M N t ∧
      Data r src dst N B xs.length n xs := by
  let I (i : ℕ) (N : Registers S A) := Data r src dst N B i n xs
  have hL : xs.length≤B := hR ▸ h.bounded.scalar (r 1)
  have hbody : ∀ i < xs.length,∀ M : Registers S A,M.scalar (r 0)=i→M.scalar (r 1)=xs.length-i→M.scalar (r 3)=1→
      Bounded B M→I i M→
      ∃ N t,t≤2 ∧ BoundedLanguage.Exec B (step r src dst) M N t ∧ Bounded B N ∧
        I (i+1) ((N.setScalar (r 0) (i+1)).setScalar (r 1) (xs.length-(i+1))) := by
    intro i hi M hi' _ _ _ hD
    obtain ⟨N,hN',hDat⟩ := step_exec r src dst hne B i n xs hN hi M hi' hD
    have hU := (hDat.bounded.setScalar (r 0) (i+1) (by omega)).setScalar (r 1) (xs.length-(i+1)) (by omega)
    exact ⟨N,2,le_rfl,hN',hDat.bounded,⟨hU,hDat.source,hDat.length,hDat.sourceBound,hDat.destBound,hDat.values,
      by simp [hDat.one]⟩⟩
  obtain ⟨N,t,ht,hN',_,_,_,_,hD⟩ := BoundedLanguage.forRange_exec (r 0) (r 1) (r 3)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (step r src dst) B xs.length 2 hL I
    (step_writesScalar r src dst _ (ne r (by decide))) (step_writesScalar r src dst _ (ne r (by decide)))
    (step_writesScalar r src dst _ (ne r (by decide))) hbody M 0 (by omega) hI (by simpa) h.one h.bounded h
  exact ⟨N,t,by simpa using ht,hN',hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.PrefixCopy
