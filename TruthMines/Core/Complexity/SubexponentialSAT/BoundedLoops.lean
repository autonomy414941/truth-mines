module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedStraight

/-! Invariant rules for finite counting loops. Each iteration is
an actual bounded command execution and the countdown contributes
exactly three high-level steps per iteration. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

open FiniteStackTM2.Structured RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def forRange (idx rem one : S) (body : Cmd S A) : Cmd S A :=
  .whileNonzero rem (.seq body (.seq (.assign .add idx idx one) (.assign .sub rem rem one)))

theorem forRange_exec (idx rem one : S) (hir : idx≠rem) (hio : idx≠one) (hro : rem≠one)
    (body : Cmd S A) (B endIdx cost : ℕ) (hEnd : endIdx≤B)
    (P : ℕ→Registers S A→Prop) (hiw : ¬body.writesScalar idx) (hrw : ¬body.writesScalar rem)
    (how : ¬body.writesScalar one)
    (hbody : ∀ i<endIdx, ∀ M : Registers S A,
      M.scalar idx=i → M.scalar rem=endIdx-i → M.scalar one=1 →
      Bounded B M → P i M →
      ∃ N t, t≤cost ∧ Exec B body M N t ∧ Bounded B N ∧
        P (i+1) ((N.setScalar idx (i+1)).setScalar rem (endIdx-(i+1))))
    (M : Registers S A) (i : ℕ) (hi : i≤endIdx)
    (hI : M.scalar idx=i) (hR : M.scalar rem=endIdx-i) (hO : M.scalar one=1)
    (hM : Bounded B M) (hP : P i M) :
    ∃ N t, t≤(cost+3)*(endIdx-i)+1 ∧ Exec B (forRange idx rem one body) M N t ∧
      Bounded B N ∧ N.scalar idx=endIdx ∧ N.scalar rem=0 ∧ N.scalar one=1 ∧ P endIdx N := by
  generalize hn : endIdx-i=n
  induction n using Nat.strong_induction_on generalizing M i with
  | h n ih =>
    by_cases he : i=endIdx
    · have hr : M.scalar rem=0 := by rw [hR,he,Nat.sub_self]
      have hn0 : n=0 := by omega
      exact ⟨M,1,by simp [hn0],Exec.whileFalse hr,hM,hI.trans he,hr,hO,he ▸ hP⟩
    · have hlt : i<endIdx := by omega
      obtain ⟨N,t,ht,h₁,hN,hNP⟩ := hbody i hlt M hI hR hO hM hP
      have hNi := (h₁.scalar_preserved idx hiw).trans hI
      have hNr := (h₁.scalar_preserved rem hrw).trans hR
      have hNo := (h₁.scalar_preserved one how).trans hO
      let U := N.setScalar idx (i+1)
      let V := U.setScalar rem (endIdx-(i+1))
      have h₂ : Exec B (.assign .add idx idx one) N U 1 := by
        simpa [U,Op.eval,hNi,hNo] using Exec.assign N .add idx idx one hN
      have hU : Bounded B U := hN.setScalar _ _ (by omega)
      have hUr : U.scalar rem=endIdx-i := by rw [Registers.scalar_set_ne _ hir.symm,hNr]
      have hUo : U.scalar one=1 := by rw [Registers.scalar_set_ne _ hio.symm,hNo]
      have h₃ : Exec B (.assign .sub rem rem one) U V 1 := by
        simpa [V,Op.eval,hUr,hUo,Nat.sub_sub] using Exec.assign U .sub rem rem one hU
      have hV : Bounded B V := hU.setScalar _ _ (by omega)
      have hVi : V.scalar idx=i+1 := by rw [Registers.scalar_set_ne _ hir,Registers.scalar_set_same]
      have hVr : V.scalar rem=endIdx-(i+1) := by simp [V]
      have hVo : V.scalar one=1 := by rw [Registers.scalar_set_ne _ hro.symm,hUo]
      obtain ⟨W,u,hu,h₄,hW,hiW,hrW,hoW,hPW⟩ := ih (endIdx-(i+1)) (by omega)
        V (i+1) (by omega) hVi hVr hVo hV hNP rfl
      refine ⟨W,1+(t+(1+1))+u,?_,Exec.whileTrue (by omega)
        (Exec.seq h₁ (Exec.seq h₂ h₃)) h₄,hW,hiW,hrW,hoW,hPW⟩
      have hu' : u≤(cost+3)*(n-1)+1 := hu.trans_eq (by congr 2; omega)
      have hsum : (cost+3)*n=(cost+3)*(n-1)+(cost+3) := by
        conv_lhs => rw [show n=n-1+1 by omega,Nat.mul_add,Nat.mul_one]
      rw [hsum]; omega

private theorem set_mem_bound (xs : List ℕ) (B v : ℕ) (hv : v≤B)
    (h : ∀ n∈xs,n≤B) (i : ℕ) : ∀ n∈xs.set i v,n≤B := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · exact hv
      · exact h n (List.mem_cons_of_mem _ hn)
    | succ i =>
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · exact h _ List.mem_cons_self
      · exact ih (fun n hn => h n (List.mem_cons_of_mem _ hn)) i n hn

omit [DecidableEq S] in
theorem Bounded.setCell {B : ℕ} {M : Registers S A} (h : Bounded B M)
    (a : A) (i v : ℕ) (hv : v≤B) : Bounded B (M.setArray a ((M.array a).set i v)) := by
  apply h.setArray
  · simpa using h.length a
  · exact set_mem_bound _ _ _ hv (h.cell a) i

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
