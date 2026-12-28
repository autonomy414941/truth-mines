module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlowerScan

/-! Pair-wise flower search using fixed width and threshold constants.
Every fixed constant is lowered by the actual register compiler. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 37} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

structure CommonData (r : Roles S) (M : Registers S A) (B m k : ℕ) : Prop where
  bound : ∀ i, M.scalar (r i)≤B
  literals : M.scalar (r 18)=m
  base : M.scalar (r 10)=clauseBase m
  capacity : M.scalar (r 26)=(clauseBase m)^k

def preparePair (r : Roles S) (threshold j p : ℕ) : RegCmd S A :=
  .seq (setConstant (r 23) j) (.seq (setConstant (r 29) (j-p))
    (.seq (setConstant (r 30) threshold) (.seq (setConstant (r 36) p)
      (.seq (.clear (r 27)) (.seq (.copy (r 26) (r 28) (ne r (by decide))) (.clear (r 33)))))))

def scanPair (r : Roles S) (a : A) (k threshold j p : ℕ) : RegCmd S A :=
  .seq (preparePair r threshold j p) (scanCodes r a k)

def pairCost (B m k : ℕ) : ℕ := 50*(B+3)+(stepCost B m k+3)*B+1

theorem preparePair_exec (r : Roles S) (B m k threshold j p : ℕ)
    (M : Registers S A) (h : CommonData r M B m k) (hj : j≤B) (hp : p≤B) (ht : threshold≤B)
    (hf : M.scalar (r 34)=0) :
    ∃ N t, t≤50*(B+3) ∧ RegExec (preparePair r threshold j p) M N t ∧
      Data r N B m k threshold j p ∧ (∀ a, N.array a=M.array a) ∧
      N.scalar (r 27)=0 ∧ N.scalar (r 28)=(clauseBase m)^k ∧ N.scalar (r 34)=0 := by
  let M₁ := M.setScalar (r 23) j
  let M₂ := M₁.setScalar (r 29) (j-p)
  let M₃ := M₂.setScalar (r 30) threshold
  let M₄ := M₃.setScalar (r 36) p
  let M₅ := M₄.setScalar (r 27) 0
  let M₆ := M₅.setScalar (r 28) (M.scalar (r 26))
  let N := M₆.setScalar (r 33) 0
  have h₁ := setConstant_exec M (r 23) j
  have h₂ := setConstant_exec M₁ (r 29) (j-p)
  have h₃ := setConstant_exec M₂ (r 30) threshold
  have h₄ := setConstant_exec M₃ (r 36) p
  have h₅ := RegExec.clear M₄ (r 27)
  have h₆ := RegExec.copy M₅ (r 26) (r 28) (ne r (by decide))
  have h₇ := RegExec.clear M₆ (r 33)
  have hM₁ : M₁.scalar (r 29)=M.scalar (r 29) := by simp [M₁]
  have hM₂ : M₂.scalar (r 30)=M.scalar (r 30) := by simp [M₂,M₁]
  have hM₃ : M₃.scalar (r 36)=M.scalar (r 36) := by simp [M₃,M₂,M₁]
  have hM₄ : M₄.scalar (r 27)=M.scalar (r 27) := by simp [M₄,M₃,M₂,M₁]
  have hM₅ : M₅.scalar (r 26)=M.scalar (r 26) := by simp [M₅,M₄,M₃,M₂,M₁]
  have hM₅' : M₅.scalar (r 28)=M.scalar (r 28) := by simp [M₅,M₄,M₃,M₂,M₁]
  have hM₆ : M₆.scalar (r 33)=M.scalar (r 33) := by simp [M₆,M₅,M₄,M₃,M₂,M₁]
  rw [hM₁] at h₂; rw [hM₂] at h₃; rw [hM₃] at h₄; rw [hM₄] at h₅
  rw [hM₅,hM₅'] at h₆; rw [hM₆] at h₇
  have hh : RegExec (preparePair r threshold j p) M N _ :=
    RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ (RegExec.seq h₄
      (RegExec.seq h₅ (RegExec.seq h₆ h₇)))))
  refine ⟨N,_,?_,hh,?_,fun _ => rfl,by simp [N,M₆,M₅,M₄,M₃,M₂,M₁],
    by simp [N,M₆,M₅,M₄,M₃,M₂,M₁,h.capacity],by simp [N,M₆,M₅,M₄,M₃,M₂,M₁,hf]⟩
  · have h23 := h.bound 23; have h29 := h.bound 29; have h30 := h.bound 30
    have h36 := h.bound 36; have h27 := h.bound 27; have h28 := h.bound 28
    have h33 := h.bound 33; have h26 := h.bound 26
    omega
  · constructor
    · intro i
      by_cases h23 : i=23
      · subst i; simp [N,M₆,M₅,M₄,M₃,M₂,M₁,hj]
      by_cases h29 : i=29
      · subst i; simp [N,M₆,M₅,M₄,M₃,M₂,M₁]; omega
      by_cases h30 : i=30
      · subst i; simp [N,M₆,M₅,M₄,M₃,M₂,M₁,ht]
      by_cases h36 : i=36
      · subst i; simp [N,M₆,M₅,M₄,M₃,M₂,M₁,hp]
      by_cases h27 : i=27
      · subst i; simp [N,M₆,M₅,M₄,M₃,M₂,M₁]
      by_cases h28 : i=28
      · subst i; simpa [N,M₆,M₅,M₄,M₃,M₂,M₁] using h.bound 26
      by_cases h33 : i=33
      · subst i; simp [N,M₆,M₅,M₄,M₃,M₂,M₁]
      simpa [N,M₆,M₅,M₄,M₃,M₂,M₁,h23,h29,h30,h36,h27,h28,h33] using h.bound i
    · simp [N,M₆,M₅,M₄,M₃,M₂,M₁,h.literals]
    · simp [N,M₆,M₅,M₄,M₃,M₂,M₁,h.base]
    · simp [N,M₆,M₅,M₄,M₃,M₂,M₁]
    · simp [N,M₆,M₅,M₄,M₃,M₂,M₁,h.capacity]
    · simp [N,M₆,M₅,M₄,M₃,M₂,M₁]
    · simp [N,M₆,M₅,M₄,M₃,M₂,M₁]
    · simp [N,M₆,M₅,M₄,M₃,M₂,M₁]
    · simp [N,M₆,M₅,M₄,M₃,M₂,M₁,hf]
    · simp [N,M₆,M₅,M₄,M₃,M₂,M₁]

theorem scanPair_exec (r : Roles S) (a : A) (k B m threshold j p : ℕ)
    (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (M : Registers S A)
    (hF : FamilyBits k F (M.array a)) (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (h : CommonData r M B m k) (hj : j≤B) (hp : p≤B) (ht : threshold≤B) (hf : M.scalar (r 34)=0) :
    ∃ N t, t≤pairCost B m k ∧ RegExec (scanPair r a k threshold j p) M N t ∧
      CommonData r N B m k ∧ FamilyBits k F (N.array a) ∧ N.scalar (r 23)=j ∧ N.scalar (r 36)=p ∧
      selectedPrefix k F threshold j p ((clauseBase m)^k) (N.scalar (r 34)) (N.scalar (r 35)) := by
  obtain ⟨P,t,ht',h₁,hP,ha,hi,hr,hf'⟩ := preparePair_exec r B m k threshold j p M h hj hp ht hf
  obtain ⟨N,u,hu,h₂,hN,hF',hselect⟩ := scanCodes_exec r a k B m threshold j p F hw P
    (by rwa [ha]) hB hmB hP hi hr hf'
  refine ⟨N,t+u,?_,RegExec.seq h₁ h₂,⟨hN.bound,hN.literals,hN.base,hN.capacity⟩,hF',
    hN.clauseSize,hN.petalSize,hselect⟩
  have hu' := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hB) _)
  unfold pairCost; omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlower
