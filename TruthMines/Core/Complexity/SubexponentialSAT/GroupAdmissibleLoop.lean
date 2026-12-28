module

public import TruthMines.Core.Complexity.SubexponentialSAT.GroupAdmissibleMachine

/-! Complete actual scan testing group admissibility. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.GroupAdmissibleMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped Classical

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def loop (r : Roles S A) (t : ℕ) (rem one acc : S) : Stmt S A :=
  allRange r.idx rem one acc (term r t)

theorem loop_run {d Q g : ℕ} (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (vs : Fin d→Fin Q→Fin g) (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool)
    (suffix : Fin d→Bool) (H U : Finset (Fin d)) (M : Registers S A) (B : ℕ)
    (rem one acc : S)
    (hM : BoundedLanguage.Bounded B M) (hB : 2≤B) (hQ : Q≤B)
    (hI : M.scalar r.idx=0) (hN : M.scalar r.size=d) (hG : M.scalar r.group=a.val)
    (hRem : M.scalar rem=d) (ho : M.scalar one=1) (ha : M.scalar acc=1)
    (hColor : ArraySpec (tableAt hd vs) (M.array r.colors))
    (hRank : ArraySpec (groupRankAt hd vs) (M.array r.ranks))
    (hDigit : ArraySpec (paddedGroupBit hd hg vs t a x suffix) (M.array r.digits))
    (hSupport : M.array r.support=supportPairWord H U)
    (hir : r.idx≠rem) (hio : r.idx≠one) (hro : rem≠one)
    (hia : r.idx≠acc) (hra : rem≠acc) (hoa : one≠acc)
    (hSize : r.size≠r.idx ∧ r.size≠rem ∧ r.size≠acc)
    (hGroup : r.group≠r.idx ∧ r.group≠rem ∧ r.group≠acc) :
    ∃ N u,u≤((term r t.val).slots+12)*d+1 ∧ Run B (loop r t.val rem one acc) M N u ∧
      BoundedLanguage.Bounded B N ∧ SumFrame r.idx rem acc M N ∧
      (N.scalar acc=1↔∀ v : GroupVariables (fun v => vs v t) a,v.val∈H→x v=true) := by
  let f (j : ℕ) : Bool :=
    if hj : j<d then
      if (⟨j,hj⟩ : Fin d)∈H ∧ vs ⟨j,hj⟩ t=a then extendGroup (fun v => vs v t) a x ⟨j,hj⟩
      else true
    else true
  obtain ⟨N,u,hu,hRun,hNb,hFr,hA⟩ := allRange_run r.idx rem one acc hir hio hro hia hra hoa (term r t.val) B d f
    M hM hI hRem ho ha (by
      intro j hj P hPb hF hj' _ _
      let v : Fin d := ⟨j,hj⟩
      have hN' := (hF.scalar _ hSize.1 hSize.2.1 hSize.2.2).trans hN
      have hG' := (hF.scalar _ hGroup.1 hGroup.2.1 hGroup.2.2).trans hG
      obtain ⟨hgg,hv⟩ := term_eval hd hg r vs t a x suffix H U P B v hPb hB hQ hj' hN' hG'
        (by simpa [hF.array] using hColor) (by simpa [hF.array] using hRank) (by simpa [hF.array] using hDigit)
        (by simpa [hF.array] using hSupport)
      refine ⟨hgg,?_⟩
      rw [hv]
      simp only [f,dite_eq_left hj]
      change (if v∈H ∧ vs v t=a then (extendGroup (fun v => vs v t) a x v).toNat else 1)=
        (if v∈H ∧ vs v t=a then extendGroup (fun v => vs v t) a x v else true).toNat
      split <;> rfl)
  refine ⟨N,u,hu,hRun,hNb,hFr,?_⟩
  rw [hA]
  have he : (allPrefix f d).toNat=1↔allPrefix f d=true := by cases allPrefix f d <;> decide
  rw [he,allPrefix_true,← all_iff (fun v => vs v t) a x H]
  constructor
  · intro h v hv
    have hh := h v.val v.isLt
    simpa [f,v.isLt,hv] using hh
  · intro h j hj
    by_cases hall : (⟨j,hj⟩ : Fin d)∈H ∧ vs ⟨j,hj⟩ t=a
    · simp only [f,dite_eq_left hj,ite_eq_left hall,h ⟨j,hj⟩ hall]
    · simp only [f,dite_eq_left hj,ite_eq_right hall]

end TruthMines.Core.Complexity.SubexponentialSAT.GroupAdmissibleMachine
