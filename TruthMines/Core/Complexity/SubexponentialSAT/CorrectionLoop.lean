module

public import TruthMines.Core.Complexity.SubexponentialSAT.CorrectionMachine

/-! The complete positive-degree coefficient is computed by the
ordinary modular sum loop. No polynomial coefficient evaluator is
assumed as a runtime operation. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.CorrectionMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped BigOperators Polynomial Classical

theorem summand_sum {d k Q g b p : ℕ} [Fact p.Prime] (hd : 0 < d) (hg : 0 < g)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (U : Finset (Fin d))
    (R : ℕ) (y : Fin g→GroupMeasurements (Fin g) Q b R) (i : LiteralIndex G) (h : ℕ) :
    (∑ w,summand (p:=p) hd hg G hw vs es hCounts t U i R h w)=
      (ringGroupedShift (S:=ZMod p) (familyIncidences G) (scanIncidenceLayout hd hg G hw vs es hCounts) R t U a x y i).coeff (h+1) := by
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  have hh := ringGroupedShift_incidenceCoeff_succ (S:=ZMod p) (familyIncidences G) L R t U a x y i h
  change (∑ w,summand (p:=p) hd hg G hw vs es hCounts t U i R h w)=
    (ringGroupedShift (S:=ZMod p) (familyIncidences G) L R t U a x y i).coeff (h+1)
  rw [hh]
  simp only [Finset.sum_filter]
  let f (j : LiteralIndex G) : ZMod p :=
    if L.copy j=L.copy i ∧ (familyIncidences G).variableOf j∈U then
      (((integerDeformation R (L.label i) (L.label j)).taylor ((t.val : ℤ)+1)).coeff (h+1) : ZMod p)
    else 0
  let q (w : Fin ((clauseBase (2*d))^k*(2*d))) := summand (p:=p) hd hg G hw vs es hCounts t U i R h w
  have he : ∀ j,f j=q (incidenceSlot (k:=k) hd G hw j).val := by
    intro j
    have hAct : rectActive (k:=k) G (incidenceSlot (k:=k) hd G hw j).val=true :=
      (rectActiveEquiv (k:=k) hd G hw j).prop
    have hCopy : (L.copy j).val=
        bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) (incidenceSlot (k:=k) hd G hw j).val.val
          (rectLabel hd hg vs es (incidenceSlot (k:=k) hd G hw j).val) := rfl
    unfold q summand f
    simp only [hAct,true_and,rectVariable_incidence hd G hw,rectFactor_incidence hd G hw,← hCopy]
    change (if L.copy j=L.copy i ∧ (familyIncidences G).variableOf j∈U then
      (((integerDeformation R (L.label i) (L.label j)).taylor ((t.val : ℤ)+1)).coeff (h+1) : ZMod p)
      else 0)=
      (if (L.copy j).val=(L.copy i).val ∧ (familyIncidences G).variableOf j∈U then
        (((integerDeformation R (L.label i) (L.label j)).taylor ((t.val : ℤ)+1)).coeff (h+1) : ZMod p) else 0)
    simp [← Fin.ext_iff]
  have hsum : (∑ w,q w)=∑ j,f j := by
    rw [rectSum hd G hw f q he]
    apply sum_congr rfl
    intro w _
    by_cases ha : rectActive (k:=k) G w=true <;> simp [ha,q,summand]
  refine hsum.trans ?_
  apply sum_congr rfl
  intro j _
  by_cases hc : L.copy j=L.copy i ∧ (familyIncidences G).variableOf j∈U <;> simp [f,hc]

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def loop (r : Roles S A) (D R t : ℕ) (rem one acc : S) : Stmt S A :=
  modSumLoop r.base.addr.idx rem one acc r.base.modulus (term r D R t)

theorem loop_run {d k Q g b p : ℕ} [Fact p.Prime] (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (i : LiteralIndex G) (R h : ℕ) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d))) (rem one acc : S)
    (hData : LocalFormMachine.Data (p:=p) hd hg r.base G hw vs es hCounts t a x suffix i R M B w)
    (H U : Finset (Fin d)) (hU : U⊆H) (y : Fin g→GroupMeasurements (Fin g) Q b R)
    (hSupport : M.array r.support=supportPairWord H U) (hDegree : M.scalar r.degree=h+1)
    (hMags : ArraySpec (fun j => (CoefficientTable.taylorValue (Q:=Q) hg R j).natAbs) (M.array r.magnitudes))
    (hSigns : ArraySpec (fun j => negativeBit (CoefficientTable.taylorValue (Q:=Q) hg R j)) (M.array r.signs))
    (hQ : Q≤B) (hB : 2*p≤B) (hT : ((Q*((g*g)^Q))*((g*g)^Q))*(2*R+1)≤B) (hR : 2*R+1≤B)
    (hir : r.base.addr.idx≠rem) (hio : r.base.addr.idx≠one) (hro : rem≠one)
    (hia : r.base.addr.idx≠acc) (hra : rem≠acc) (hoa : one≠acc)
    (hne : ∀ u∈LocalFormMachine.staticScalars r.base,u≠r.base.addr.idx ∧ u≠rem ∧ u≠acc)
    (hDeg : r.degree≠r.base.addr.idx ∧ r.degree≠rem ∧ r.degree≠acc)
    (hI : M.scalar r.base.addr.idx=0) (hRem : M.scalar rem=(clauseBase (2*d))^k*(2*d))
    (ho : M.scalar one=1) (ha : M.scalar acc=0) :
    ∃ N u,u≤((term r ((g*g)^Q) R t.val).slots+14)*((clauseBase (2*d))^k*(2*d))+1 ∧
      Run B (loop r ((g*g)^Q) R t.val rem one acc) M N u ∧
      BoundedLanguage.Bounded B N ∧ SumFrame r.base.addr.idx rem acc M N ∧
      N.scalar acc=((ringGroupedShift (S:=ZMod p) (familyIncidences G) (scanIncidenceLayout hd hg G hw vs es hCounts)
        R t U a x y i).coeff (h+1)).val := by
  let n := (clauseBase (2*d))^k*(2*d)
  let f (j : ℕ) : ℕ := if hj : j<n then (summand (p:=p) hd hg G hw vs es hCounts t U i R h ⟨j,hj⟩).val else 0
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hm := hne r.base.modulus (by simp [LocalFormMachine.staticScalars])
  obtain ⟨N,u,hu,hN,hNb,hFr,hAcc⟩ := modSumLoop_run r.base.addr.idx rem one acc r.base.modulus hir hio hro hia hra hoa
    hm.1.symm hm.2.1.symm hm.2.2.symm (term r ((g*g)^Q) R t.val) B p n 0 hp hp
    f M hData.addresses.bounded hI hRem ho ha hData.prime (by
      intro j hj P hP hFP hj' _ hAcc
      let j' : Fin n := ⟨j,hj⟩
      have hD := hData.transfer hd hg r.base G hw vs es hCounts t a x suffix i R M P B w j' rem acc hP hj' hFP hne
      obtain ⟨hG,hV⟩ := term_eval hd hg r G hw vs es hCounts t a x suffix i R h P B j' hD H U hU
        (by rw [hFP.array]; exact hSupport) ((hFP.scalar _ hDeg.1 hDeg.2.1 hDeg.2.2).trans hDegree)
        (by simpa [hFP.array] using hMags) (by simpa [hFP.array] using hSigns) hQ hB hT hR
      have hv : f j=(summand (p:=p) hd hg G hw vs es hCounts t U i R h j').val := by simp [f,hj,j']
      have hlt : f j<p := by rw [hv]; exact ZMod.val_lt _
      have haccLt : P.scalar acc<p := by rw [hAcc]; exact Nat.mod_lt _ hp
      exact ⟨hG,hV.trans hv.symm,by omega⟩)
  refine ⟨N,u,hu,hN,hNb,hFr,?_⟩
  rw [hAcc,zero_add,← summand_sum hd hg G hw vs es hCounts t a x U R y i h]
  have he : ∑ j∈Finset.range n,f j=∑ j : Fin n,(summand (p:=p) hd hg G hw vs es hCounts t U i R h j).val := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp [f,j.isLt]
  rw [he]
  have hh : ((∑ j : Fin n,(summand (p:=p) hd hg G hw vs es hCounts t U i R h j).val : ℕ) : ZMod p)=
      ∑ j : Fin n,summand (p:=p) hd hg G hw vs es hCounts t U i R h j := by
    push_cast
    simp
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hh

end TruthMines.Core.Complexity.SubexponentialSAT.CorrectionMachine
