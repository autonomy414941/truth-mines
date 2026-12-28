module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionProgram

/-! Counted-loop rule for compound-expression code, with the exact
time of the two control updates included. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression

open FiniteStackTM2.Structured RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def rangeBody (idx rem one : S) (body : Stmt S A) : Stmt S A :=
  .seq body (.seq (.set idx (.binary .add (.reg idx) (.reg one)))
    (.set rem (.binary .sub (.reg rem) (.reg one))))

def forRange (idx rem one : S) (body : Stmt S A) : Stmt S A :=
  .whileNonzero rem (rangeBody idx rem one body)

theorem forRange_run (idx rem one : S) (hir : idx≠rem) (hio : idx≠one) (hro : rem≠one)
    (body : Stmt S A) (B endIdx cost : ℕ) (hEnd : endIdx≤B)
    (P : ℕ→Registers S A→Prop)
    (hbody : ∀ i < endIdx,∀ M : Registers S A,
      M.scalar idx=i → M.scalar rem=endIdx-i → M.scalar one=1 →
      Bounded B M → P i M →
      ∃ N t,t≤cost ∧ Run B body M N t ∧
        N.scalar idx=i ∧ N.scalar rem=endIdx-i ∧ N.scalar one=1 ∧
        P (i+1) ((N.setScalar idx (i+1)).setScalar rem (endIdx-(i+1))))
    (M : Registers S A) (i : ℕ) (hi : i≤endIdx)
    (hI : M.scalar idx=i) (hR : M.scalar rem=endIdx-i) (hO : M.scalar one=1)
    (hM : Bounded B M) (hP : P i M) :
    ∃ N t,t≤(cost+9)*(endIdx-i)+1 ∧ Run B (forRange idx rem one body) M N t ∧
      N.scalar idx=endIdx ∧ N.scalar rem=0 ∧ N.scalar one=1 ∧ P endIdx N := by
  generalize hn : endIdx-i=n
  induction n using Nat.strong_induction_on generalizing M i with
  | h n ih =>
    by_cases he : i=endIdx
    · have hr : M.scalar rem=0 := by simp [hR,he]
      have hn0 : n=0 := by omega
      exact ⟨M,1,by simp [hn0],Run.whileFalse hr,hI.trans he,hr,hO,he ▸ hP⟩
    · have hlt : i<endIdx := by omega
      obtain ⟨N,t,ht,h₁,hNi,hNr,hNo,hNP⟩ := hbody i hlt M hI hR hO hM hP
      have hN := h₁.bounded hM
      let U := N.setScalar idx (i+1)
      let V := U.setScalar rem (endIdx-(i+1))
      have h₂ : Run B (.set idx (.binary .add (.reg idx) (.reg one))) N U 4 := by
        have hg : (Expr.binary .add (.reg idx) (.reg one) : Expr S A).Good B N := by
          change N.scalar idx≤B ∧ N.scalar one≤B ∧ N.scalar idx+N.scalar one≤B
          exact ⟨hN.scalar _,hN.scalar _,by omega⟩
        simpa [U,Expr.eval,Expr.slots,Op.eval,hNi,hNo] using Run.set N idx _ hg
      have hU := h₂.bounded hN
      have hUr : U.scalar rem=endIdx-i := by rw [Registers.scalar_set_ne _ hir.symm,hNr]
      have hUo : U.scalar one=1 := by rw [Registers.scalar_set_ne _ hio.symm,hNo]
      have h₃ : Run B (.set rem (.binary .sub (.reg rem) (.reg one))) U V 4 := by
        have hg : (Expr.binary .sub (.reg rem) (.reg one) : Expr S A).Good B U := by
          exact ⟨hU.scalar _,hU.scalar _,(Nat.sub_le _ _).trans (hU.scalar _)⟩
        simpa [V,Expr.eval,Expr.slots,Op.eval,hUr,hUo,Nat.sub_sub] using Run.set U rem _ hg
      have hV := h₃.bounded hU
      have hVi : V.scalar idx=i+1 := by rw [Registers.scalar_set_ne _ hir,Registers.scalar_set_same]
      have hVr : V.scalar rem=endIdx-(i+1) := by simp [V]
      have hVo : V.scalar one=1 := by rw [Registers.scalar_set_ne _ hro.symm,hUo]
      obtain ⟨W,u,hu,h₄,hiW,hrW,hoW,hPW⟩ := ih (endIdx-(i+1)) (by omega)
        V (i+1) (by omega) hVi hVr hVo hV hNP rfl
      refine ⟨W,1+(t+(4+4))+u,?_,Run.whileTrue (by omega)
        (Run.seq h₁ (Run.seq h₂ h₃)) h₄,hiW,hrW,hoW,hPW⟩
      have hu' : u≤(cost+9)*(n-1)+1 := hu.trans_eq (by congr 2; omega)
      have hsum : (cost+9)*n=(cost+9)*(n-1)+(cost+9) := by
        conv_lhs => rw [show n=n-1+1 by omega,Nat.mul_add,Nat.mul_one]
      rw [hsum]; omega

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage.Expression
