module

public import TruthMines.Core.Complexity.SubexponentialSAT.LocalFormReframe
public import TruthMines.Core.Complexity.SubexponentialSAT.IncidenceAddresses
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionSetup

/-! Load the label, copy and factor group of an actual occupied target
incidence. No inverse-placement search occurs at runtime. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.TargetLoad

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped Classical

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def targetAddress (r : LocalFormMachine.Roles S A) (slot : S) : LabelExpression.Roles S :=
  ⟨slot,r.addr.literals,r.addr.vcount,r.addr.fcount⟩

def controls (r : LocalFormMachine.Roles S A) (slot : S) : Fin 6→S :=
  ![slot,r.targetLabel,r.targetCopy,r.targetColor,r.addr.literals,r.addr.fcount]

def setup (r : LocalFormMachine.Roles S A) (slot : S) (t : ℕ) : List (S×Expr S A) :=
  [(r.targetLabel,.lookup r.label (.reg slot)),(r.targetCopy,.lookup r.ranks (.reg slot)),
    (r.targetColor,.lookup r.ec (factorAddress (targetAddress r slot) t))]

def load (r : LocalFormMachine.Roles S A) (slot : S) (t : ℕ) : Stmt S A :=
  setMany (setup r slot t)

theorem load_run {d k Q g b : ℕ} (hd : 0 < d) (hg : 0 < g) (r : LocalFormMachine.Roles S A) (slot : S)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (i : LiteralIndex G) (M : Registers S A) (B : ℕ)
    (hAddr : LabelExpression.Data hd (targetAddress r slot) r.vc r.ec vs es M B (incidenceSlot (k:=k) hd G hw i).val)
    (hLabel : ArraySpec (fun j => (rectLabel hd hg vs es j).val) (M.array r.label))
    (hRankLen : (M.array r.ranks).length=(clauseBase (2*d))^k*(2*d))
    (hRanks : ∀ j : Fin ((clauseBase (2*d))^k*(2*d)),rectActive (k:=k) G j=true →
      (M.array r.ranks)[j.val]?.getD 0=bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) j.val (rectLabel hd hg vs es j))
    (hne : Function.Injective (controls r slot)) (hQ : Q≤B) :
    ∃ N,Run B (load r slot t.val) M N (setManyCost (setup r slot t.val)) ∧
      BoundedLanguage.Bounded B N ∧ N.array=M.array ∧
      (∀ s : S,s≠r.targetLabel→s≠r.targetCopy→s≠r.targetColor→N.scalar s=M.scalar s) ∧
      N.scalar r.targetLabel=(labelPack hg ((scanIncidenceLayout hd hg G hw vs es hCounts).label i)).val ∧
      N.scalar r.targetCopy=((scanIncidenceLayout hd hg G hw vs es hCounts).copy i).val ∧
      N.scalar r.targetColor=(es (factorCode G hw i.1) t).val := by
  let w := (incidenceSlot (k:=k) hd G hw i).val
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  have hm := hAddr.bounded
  have hI : M.scalar slot=w.val := hAddr.idx
  have hne' {i j : Fin 6} (h : i≠j) : controls r slot i≠controls r slot j := fun he => h (hne he)
  have hSL : slot≠r.targetLabel := hne' (by decide : (0:Fin 6)≠1)
  have hSC : slot≠r.targetCopy := hne' (by decide : (0:Fin 6)≠2)
  have hLS : r.addr.literals≠r.targetLabel := hne' (by decide : (4:Fin 6)≠1)
  have hLC : r.addr.literals≠r.targetCopy := hne' (by decide : (4:Fin 6)≠2)
  have hFS : r.addr.fcount≠r.targetLabel := hne' (by decide : (5:Fin 6)≠1)
  have hFC : r.addr.fcount≠r.targetCopy := hne' (by decide : (5:Fin 6)≠2)
  have hCL : r.targetCopy≠r.targetLabel := hne' (by decide : (2:Fin 6)≠1)
  have hTL : r.targetLabel≠r.targetColor := hne' (by decide : (1:Fin 6)≠3)
  have hTC : r.targetCopy≠r.targetColor := hne' (by decide : (2:Fin 6)≠3)
  obtain ⟨hLG,hLV⟩ := lookup_index M B r.label slot hm hLabel w hI
  have hL : (Expr.lookup r.label (.reg slot)).eval M=(labelPack hg (L.label i)).val := by
    rw [hLV]
    exact congrArg Fin.val (rectLabel_incidence hd hg G hw vs es i)
  let P := M.setScalar r.targetLabel (labelPack hg (L.label i)).val
  have hP : BoundedLanguage.Bounded B P := hm.setScalar _ _ (hL ▸ Expr.good_bound hLG)
  have hPidx : P.scalar slot=w.val := by simp [P,Registers.scalar_set_ne _ hSL,hI]
  have hRank : (Expr.lookup r.ranks (.reg slot)).Good B P := ⟨hP.scalar _,by
    change P.scalar slot < (M.array r.ranks).length
    rw [hPidx,hRankLen]
    exact w.isLt,by
    change (M.array r.ranks)[P.scalar slot]?.getD 0≤B
    have hh : P.scalar slot < (M.array r.ranks).length := by rw [hPidx,hRankLen]; exact w.isLt
    rw [List.getElem?_eq_getElem hh,Option.getD_some]
    exact hm.cell _ _ (List.getElem_mem _)⟩
  have hRV : (Expr.lookup r.ranks (.reg slot)).eval P=(L.copy i).val := by
    change (M.array r.ranks)[P.scalar slot]?.getD 0=_
    rw [hPidx,hRanks w (rectActiveEquiv (k:=k) hd G hw i).prop]
    rfl
  let U := P.setScalar r.targetCopy (L.copy i).val
  have hU : BoundedLanguage.Bounded B U := hP.setScalar _ _ (hRV ▸ Expr.good_bound hRank)
  -- Only the factor address is needed. Its two scalar parameters
  -- and the physical slot have not changed in the first two writes.
  let e := rectFactor hd w
  have hLit : M.scalar r.addr.literals=2*d := hAddr.literals
  have hFCount : M.scalar r.addr.fcount=(clauseBase (2*d))^k := hAddr.fcount
  have he : (factorIndex (A:=A) (targetAddress r slot)).eval U=e.val := by
    simp [factorIndex,Expr.eval,Op.eval,rectFactor,e,targetAddress,P,U,Registers.scalar_set_ne _ hSL,
      Registers.scalar_set_ne _ hSC,Registers.scalar_set_ne _ hLS,Registers.scalar_set_ne _ hLC,hI,hLit]
  have heG : (factorIndex (A:=A) (targetAddress r slot)).Good B U :=
    ⟨hU.scalar _,hU.scalar _,(Nat.div_le_self _ _).trans (hU.scalar _)⟩
  have hfCount : U.scalar r.addr.fcount=(clauseBase (2*d))^k := by
    simp [U,P,Registers.scalar_set_ne _ hFS,Registers.scalar_set_ne _ hFC,hFCount]
  have hEA : (factorAddress (A:=A) (targetAddress r slot) t.val).eval U=(tableIndex t e).val := by
    change t.val*U.scalar r.addr.fcount+(factorIndex (A:=A) (targetAddress r slot)).eval U=t.val*((clauseBase (2*d))^k)+e.val
    rw [hfCount,he]
  have hEL := hm.length r.ec
  rw [hAddr.eTable.length] at hEL
  have hProd : t.val*((clauseBase (2*d))^k)≤B := (Nat.mul_le_mul_right _ t.isLt.le).trans hEL
  have hEAG : (factorAddress (A:=A) (targetAddress r slot) t.val).Good B U :=
    ⟨⟨t.isLt.le.trans hQ,hU.scalar _,by change t.val*U.scalar r.addr.fcount≤B; rw [hfCount]; exact hProd⟩,
      heG,by change (factorAddress (A:=A) (targetAddress r slot) t.val).eval U≤B
             rw [hEA]; exact (tableIndex t e).isLt.le.trans hEL⟩
  obtain ⟨hCG,hCV⟩ := lookup_expr U B r.ec (factorAddress (targetAddress r slot) t.val) hU hAddr.eTable (tableIndex t e) hEA hEAG
  rw [tableAt_index] at hCV
  have hC : (Expr.lookup r.ec (factorAddress (targetAddress r slot) t.val)).eval U=(es (factorCode G hw i.1) t).val := by
    rw [hCV,show e=factorCode G hw i.1 from rectFactor_incidence hd G hw i]
  let N := U.setScalar r.targetColor (es (factorCode G hw i.1) t).val
  have hGood : setManyGood B (setup r slot t.val) M := by
    change (Expr.lookup r.label (.reg slot)).Good B M ∧
      (Expr.lookup r.ranks (.reg slot)).Good B (M.setScalar r.targetLabel ((Expr.lookup r.label (.reg slot)).eval M)) ∧ _
    rw [hL]
    change _ ∧ (Expr.lookup r.ranks (.reg slot)).Good B P ∧ _
    refine ⟨hLG,hRank,?_⟩
    change (Expr.lookup r.ec (factorAddress (targetAddress r slot) t.val)).Good B (P.setScalar r.targetCopy
      ((Expr.lookup r.ranks (.reg slot)).eval P)) ∧ True
    rw [hRV]
    exact ⟨hCG,trivial⟩
  have hRun : Run B (load r slot t.val) M N (setManyCost (setup r slot t.val)) := by
    have hh := setMany_run (setup r slot t.val) M B hGood
    change Run B (load r slot t.val) M (setManyState (setup r slot t.val) M) _ at hh
    have hRV' : (Expr.lookup r.ranks (.reg slot)).eval (M.setScalar r.targetLabel (labelPack hg (L.label i)).val)=(L.copy i).val := hRV
    have hC' : (Expr.lookup r.ec (factorAddress (targetAddress r slot) t.val)).eval
        ((M.setScalar r.targetLabel (labelPack hg (L.label i)).val).setScalar r.targetCopy (L.copy i).val)=(es (factorCode G hw i.1) t).val := hC
    have heq : setManyState (setup r slot t.val) M=N := by
      simp only [setup,setManyState,hL,hRV',hC']
      rfl
    rw [heq] at hh
    exact hh
  refine ⟨N,hRun,hRun.bounded hm,rfl,?_,?_,?_,?_⟩
  · intro s hs1 hs2 hs3
    simp [N,U,P,Registers.scalar_set_ne _ hs1,Registers.scalar_set_ne _ hs2,Registers.scalar_set_ne _ hs3]
  · simp [N,U,P,Registers.scalar_set_ne _ hTL,Registers.scalar_set_ne _ hCL.symm,L]
  · simp [N,U,Registers.scalar_set_ne _ hTC,L]
  · simp [N]

end TruthMines.Core.Complexity.SubexponentialSAT.TargetLoad
