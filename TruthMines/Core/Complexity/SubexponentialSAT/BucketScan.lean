module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionArraySpec
public import TruthMines.Core.Complexity.SubexponentialSAT.LabelRank

/-! Actual one-pass construction of the label counts and incidence ranks.
The input is the occupied-address bitmap and bounded numeric labels.
All written copy indices are counts of preceding occupied addresses. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BucketScan

open FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary
open BoundedLanguage

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 6 ↪ S
-- physical index, remaining, one, enabled flag, label, rank

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 6} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 6} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def enabledStep (r : Roles S) (labels counts ranks : A) : Stmt S A :=
  .seq (.set (r 4) (.lookup labels (.reg (r 0))))
    (.seq (.set (r 5) (.lookup counts (.reg (r 4))))
      (.seq (.put ranks (.reg (r 0)) (.reg (r 5)))
        (.put counts (.reg (r 4)) (.binary .add (.reg (r 5)) (.reg (r 2))))))

def step (r : Roles S) (bits labels counts ranks : A) : Stmt S A :=
  .seq (.set (r 3) (.lookup bits (.reg (r 0))))
    (.ifNonzero (r 3) (enabledStep r labels counts ranks) .skip)

structure Data {n D : ℕ} (r : Roles S) (bits labels counts ranks : A)
    (active : Fin n→Bool) (label : Fin n→Fin D) (M : Registers S A) (B j : ℕ) : Prop where
  bounded : BoundedLanguage.Bounded B M
  bitData : ArraySpec (fun i => (active i).toNat) (M.array bits)
  labelData : ArraySpec (fun i => (label i).val) (M.array labels)
  countData : ArraySpec (bucketPrefix active label j) (M.array counts)
  rankLength : (M.array ranks).length=n
  rankPrefix : ∀ i : Fin n,i.val < j → active i=true →
    (M.array ranks)[i.val]?.getD 0=bucketPrefix active label i.val (label i)
  one : M.scalar (r 2)=1

theorem step_run {n D : ℕ} (r : Roles S) (bits labels counts ranks : A)
    (hcb : counts≠bits) (hcl : counts≠labels) (hrb : ranks≠bits) (hrl : ranks≠labels)
    (hcr : counts≠ranks) (active : Fin n→Bool) (label : Fin n→Fin D)
    (M : Registers S A) (B j : ℕ) (hj : j < n) (hI : M.scalar (r 0)=j)
    (hRem : M.scalar (r 1)=n-j) (h : Data r bits labels counts ranks active label M B j) :
    ∃ N t,t≤25 ∧ Run B (step r bits labels counts ranks) M N t ∧
      N.scalar (r 0)=j ∧ N.scalar (r 1)=n-j ∧ Data r bits labels counts ranks active label N B (j+1) := by
  let i : Fin n := ⟨j,hj⟩
  let P := M.setScalar (r 3) (active i).toNat
  obtain ⟨hg,hv⟩ := lookup_index M B bits (r 0) h.bounded h.bitData i hI
  have h₁ : Run B (.set (r 3) (.lookup bits (.reg (r 0)))) M P 3 := by
    simpa [P,hv,Expr.slots] using Run.set M (r 3) _ hg
  have hP := h₁.bounded h.bounded
  have hnB : n≤B := h.rankLength ▸ h.bounded.length ranks
  by_cases ha : active i=true
  · let a := label i
    let v := bucketPrefix active label j a
    let Q := P.setScalar (r 4) a.val
    let U := Q.setScalar (r 5) v
    let V := U.setArray ranks ((M.array ranks).set j v)
    let N := V.setArray counts ((M.array counts).set a.val (v+1))
    obtain ⟨hg₂,hv₂⟩ := lookup_index P B labels (r 0) hP h.labelData i (by simp [P,hI,i])
    have h₂ : Run B (.set (r 4) (.lookup labels (.reg (r 0)))) P Q 3 := by
      simpa [Q,a,hv₂,Expr.slots] using Run.set P (r 4) _ hg₂
    have hQ := h₂.bounded hP
    obtain ⟨hg₃,hv₃⟩ := lookup_index Q B counts (r 4) hQ h.countData a (by simp [Q])
    have h₃ : Run B (.set (r 5) (.lookup counts (.reg (r 4)))) Q U 3 := by
      simpa [U,v,hv₃,Expr.slots] using Run.set Q (r 5) _ hg₃
    have hU := h₃.bounded hQ
    have hg₄i : (Expr.reg (r 0) : Expr S A).Good B U := hU.scalar _
    have hg₄e : (Expr.reg (r 5) : Expr S A).Good B U := hU.scalar _
    have h₄ : Run B (.put ranks (.reg (r 0)) (.reg (r 5))) U V 3 := by
      have hb : U.scalar (r 0) < (U.array ranks).length := by simp [U,Q,P,hI,h.rankLength,hj]
      simpa [V,U,Q,P,Expr.eval,Expr.slots,hI] using Run.put U ranks (.reg (r 0)) (.reg (r 5)) hg₄i hg₄e hb
    have hV := h₄.bounded hU
    have hbv : v+1≤B := by
      have hh := bucketPrefix_succ active label j hj a
      have hb : active ⟨j,hj⟩=true := ha
      have he : label ⟨j,hj⟩=a := rfl
      rw [ite_eq_left (show active ⟨j,hj⟩=true ∧ label ⟨j,hj⟩=a from ⟨hb,he⟩)] at hh
      change bucketPrefix active label j a+1≤B
      rw [← hh]
      exact (bucketPrefix_le active label (j+1) a).trans hnB
    have hg₅ : (Expr.binary .add (.reg (r 5)) (.reg (r 2)) : Expr S A).Good B V := by
      change V.scalar (r 5)≤B ∧ V.scalar (r 2)≤B ∧ V.scalar (r 5)+V.scalar (r 2)≤B
      exact ⟨hV.scalar _,hV.scalar _,by simpa [V,U,Q,P,h.one] using hbv⟩
    have hb : V.scalar (r 4) < (V.array counts).length := by
      rw [show V.scalar (r 4)=a.val by simp [V,U,Q],show V.array counts=M.array counts by
        simp [V,U,Q,P,Registers.array_set_ne _ hcr]]
      rw [h.countData.length]
      exact a.isLt
    have hg₅i : (Expr.reg (r 4) : Expr S A).Good B V := hV.scalar _
    have h₅ : Run B (.put counts (.reg (r 4)) (.binary .add (.reg (r 5)) (.reg (r 2)))) V N 5 := by
      simpa [N,V,U,Q,P,Expr.eval,Expr.slots,Op.eval,h.one,Registers.array_set_ne _ hcr] using
        Run.put V counts (.reg (r 4)) (.binary .add (.reg (r 5)) (.reg (r 2))) hg₅i hg₅ hb
    have hN := h₅.bounded hV
    refine ⟨N,3+(1+(3+(3+(3+5)))),by decide,Run.seq h₁
      (Run.ifTrue (by simp [P,ha]) (Run.seq h₂ (Run.seq h₃ (Run.seq h₄ h₅)))),
      by simp [N,V,U,Q,P,hI],by simp [N,V,U,Q,P,hRem],⟨hN,?_,?_,?_,?_,?_,?_⟩⟩
    · simpa [N,V,U,Q,P,Registers.array_set_ne _ hcb.symm,Registers.array_set_ne _ hrb.symm] using h.bitData
    · simpa [N,V,U,Q,P,Registers.array_set_ne _ hcl.symm,Registers.array_set_ne _ hrl.symm] using h.labelData
    · have he := h.countData.set a (v+1)
      rw [show N.array counts=(M.array counts).set a.val (v+1) by simp [N]]
      apply he.congr
      intro b
      rw [bucketPrefix_succ active label j hj b]
      by_cases hba : b=a
      · subst b
        simp [v,a,i,ha]
      · have hne : label ⟨j,hj⟩≠b := fun hh => hba hh.symm
        simp [hba,hne]
    · simp [N,V,U,Q,P,Registers.array_set_ne _ hcr.symm,h.rankLength]
    · intro w hw hwact
      rw [show N.array ranks=(M.array ranks).set j v by simp [N,V,Registers.array_set_ne _ hcr.symm]]
      have hwl : w.val < (M.array ranks).length := by rw [h.rankLength]; exact w.isLt
      have hw' : w.val < ((M.array ranks).set j v).length := by simpa using hwl
      rw [List.getElem?_eq_getElem hw',Option.getD_some,List.getElem_set]
      by_cases he : w=i
      · subst w
        simp [i,v,a]
      · have hne : j≠w.val := fun hh => he (Fin.ext hh.symm)
        simp only [hne,ite_false]
        simpa [List.getElem?_eq_getElem hwl] using h.rankPrefix w (by omega) hwact
    · simp [N,V,U,Q,P,h.one]
  · have hzero : P.scalar (r 3)=0 := by simp [P,ha]
    refine ⟨P,3+(1+1),by decide,Run.seq h₁ (Run.ifFalse hzero (Run.skip P)),
      by simp [P,hI],by simp [P,hRem],⟨hP,h.bitData,h.labelData,?_,h.rankLength,?_,by simp [P,h.one]⟩⟩
    · apply h.countData.congr
      intro b
      rw [bucketPrefix_succ active label j hj b]
      simp [show active ⟨j,hj⟩≠true from ha]
    · intro w hw hwact
      have hne : w.val≠j := fun hh => ha (by have he : w=i := Fin.ext hh; simpa [he] using hwact)
      exact h.rankPrefix w (by omega) hwact

def loop (r : Roles S) (bits labels counts ranks : A) : Stmt S A :=
  Expression.forRange (r 0) (r 1) (r 2) (step r bits labels counts ranks)

theorem loop_run {n D : ℕ} (r : Roles S) (bits labels counts ranks : A)
    (hcb : counts≠bits) (hcl : counts≠labels) (hrb : ranks≠bits) (hrl : ranks≠labels)
    (hcr : counts≠ranks) (active : Fin n→Bool) (label : Fin n→Fin D)
    (M : Registers S A) (B : ℕ) (hI : M.scalar (r 0)=0) (hRem : M.scalar (r 1)=n)
    (h : Data r bits labels counts ranks active label M B 0) :
    ∃ N t,t≤34*n+1 ∧ Run B (loop r bits labels counts ranks) M N t ∧
      Data r bits labels counts ranks active label N B n := by
  let I (j : ℕ) (N : Registers S A) := Data r bits labels counts ranks active label N B j
  have hnB : n≤B := h.rankLength ▸ h.bounded.length ranks
  have hbody : ∀ j < n,∀ M : Registers S A,M.scalar (r 0)=j→M.scalar (r 1)=n-j→M.scalar (r 2)=1→
      BoundedLanguage.Bounded B M→I j M→
      ∃ N t,t≤25 ∧ Run B (step r bits labels counts ranks) M N t ∧
        N.scalar (r 0)=j ∧ N.scalar (r 1)=n-j ∧ N.scalar (r 2)=1 ∧
        I (j+1) ((N.setScalar (r 0) (j+1)).setScalar (r 1) (n-(j+1))) := by
    intro j hj M hj' hr _ _ hM
    obtain ⟨N,t,ht,hN,hNi,hNr,hDat⟩ := step_run r bits labels counts ranks hcb hcl hrb hrl hcr active label M B j hj hj' hr hM
    let U := (N.setScalar (r 0) (j+1)).setScalar (r 1) (n-(j+1))
    have hU := (hDat.bounded.setScalar (r 0) (j+1) (by omega)).setScalar (r 1) (n-(j+1)) (by omega)
    exact ⟨N,t,ht,hN,hNi,hNr,hDat.one,
      ⟨hU,hDat.bitData,hDat.labelData,hDat.countData,hDat.rankLength,hDat.rankPrefix,by simp [hDat.one]⟩⟩
  obtain ⟨N,t,ht,hN,_,_,_,hD⟩ := Expression.forRange_run (r 0) (r 1) (r 2)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (step r bits labels counts ranks)
    B n 25 hnB I hbody M 0 (by omega) hI (by simpa) h.one h.bounded h
  exact ⟨N,t,by simpa using ht,hN,hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.BucketScan
