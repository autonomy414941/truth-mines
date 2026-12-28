module

public import TruthMines.Core.Complexity.SubexponentialSAT.LocalFormMachine

/-! The bounded slot scan yields exactly the local form in the prime
residue field, including multiplicities and zeroed inactive slots. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LocalFormMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression
open scoped BigOperators Classical

theorem summand_sum {d k Q g b p : ℕ} [Fact p.Prime] (hd : 0 < d) (hg : 0 < g)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool)
    (i : LiteralIndex G) (R : ℕ) :
    (∑ w,summand (p:=p) hd hg G hw vs es hCounts t a x i R w)=
      ringLocalForm (S:=ZMod p) (familyIncidences G) (scanIncidenceLayout hd hg G hw vs es hCounts) R t
        (extendGroup (fun v => vs v t) a x) i := by
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  let X := extendGroup (fun v => vs v t) a x
  rw [ringLocalForm_incidenceSum]
  simp only [Finset.sum_filter]
  let f (j : LiteralIndex G) : ZMod p :=
    if L.copy j=L.copy i ∧ (L.label j t).1=L.factorSchedule ((familyIncidences G).clauseOf i) t then
      (integerLocalCoefficient R (L.label i) (L.label j) t : ZMod p)*(if X ((familyIncidences G).variableOf j) then 1 else 0)
    else 0
  let q (w : Fin ((clauseBase (2*d))^k*(2*d))) :=
    summand (p:=p) hd hg G hw vs es hCounts t a x i R w
  change (∑ w,q w)=∑ j,f j
  have he : ∀ j,f j=q (incidenceSlot (k:=k) hd G hw j).val := by
    intro j
    have hAct : rectActive (k:=k) G (incidenceSlot (k:=k) hd G hw j).val=true :=
      (rectActiveEquiv (k:=k) hd G hw j).prop
    have hCopy : (L.copy j).val=
        bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) (incidenceSlot (k:=k) hd G hw j).val.val
          (rectLabel hd hg vs es (incidenceSlot (k:=k) hd G hw j).val) := rfl
    unfold q summand f
    simp only [hAct,true_and,rectVariable_incidence hd G hw,rectFactor_incidence hd G hw,← hCopy]
    change (if L.copy j=L.copy i ∧ (L.label j t).1=L.factorSchedule ((familyIncidences G).clauseOf i) t then
      (integerLocalCoefficient R (L.label i) (L.label j) t : ZMod p)*(if X ((familyIncidences G).variableOf j) then 1 else 0)
      else 0)=
      (if (L.copy j).val=(L.copy i).val ∧ (L.label j t).1=L.factorSchedule ((familyIncidences G).clauseOf i) t ∧ X ((familyIncidences G).variableOf j)=true then
        (integerLocalCoefficient R (L.label i) (L.label j) t : ZMod p) else 0)
    have hEq : (L.copy j).val=(L.copy i).val↔L.copy j=L.copy i := Fin.ext_iff.symm
    simp only [hEq]
    by_cases hC : L.copy j=L.copy i <;> by_cases hF : (L.label j t).1=L.factorSchedule ((familyIncidences G).clauseOf i) t <;>
      cases hX : X ((familyIncidences G).variableOf j) <;> simp [hC,hF]
  have hs := rectSum hd G hw f q he
  rw [hs]
  apply sum_congr rfl
  intro w _
  by_cases ha : rectActive (k:=k) G w=true
  · simp [ha]
  · simp [ha,q,summand]

end TruthMines.Core.Complexity.SubexponentialSAT.LocalFormMachine
