module

public import TruthMines.Core.Complexity.SubexponentialSAT.MeasurementTable
public import TruthMines.Core.Complexity.SubexponentialSAT.RectangularFold

/-! A group measurement is the signed sum over occupied physical
slots in the specified copy and group. All integers are in the
specified centered digit interval by the injection into labels. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Classical
open Finset Sparsification

theorem groupMeasurement_incidenceSum {V E I α : Type} [Fintype V] [Fintype E] [Fintype I]
    [Fintype α] [LinearOrder α] {Q b : ℕ} {v : I→V} {f : I→E}
    (L : IncidenceLayout v f Q b α) (t : Fin Q) (x : V→Bool) (c : Fin b)
    (a : ArrayLabel (Fin Q) α) (g : α) :
    groupMeasurement L t x c a g=
      ∑ j∈univ.filter (fun j : I => L.copy j=c ∧ (L.label j t).1=g),
        arrayIntegerMode a (L.label j)*(if x (v j) then 1 else 0) := by
  classical
  unfold groupMeasurement placedBit
  simp only [Finset.sum_filter,Finset.mul_sum]
  rw [show (∑ w : ArrayLabel (Fin Q) α,
      if (w t).1=g then
        ∑ j : I,arrayIntegerMode a w*(if L.copy j=c ∧ L.label j=w then (if x (v j) then 1 else 0) else 0)
      else 0) =
      ∑ w : ArrayLabel (Fin Q) α,∑ j : I,
        if (w t).1=g then
          arrayIntegerMode a w*(if L.copy j=c ∧ L.label j=w then (if x (v j) then 1 else 0) else 0)
        else 0 from by
    apply sum_congr rfl
    intro w _
    split <;> simp_all]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hc : L.copy j=c
  · by_cases hG : (L.label j t).1=g
    · rw [sum_eq_single (L.label j)]
      · simp [hc,hG]
      · intro w _ hne
        simp [hc,Ne.symm hne]
      · simp
    · simp only [hc,hG,true_and,ite_false]
      apply sum_eq_zero
      intro w _
      by_cases he : L.label j=w
      · subst w; simp [hG]
      · simp [he]
  · simp [hc]

namespace MeasurementMachine

noncomputable def summand {d k Q g b : ℕ} (hd : 0 < d) (hg : 0 < g)
    (G : ClauseFamily (Fin d×Bool)) (_hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (_hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool)
    (c : Fin b) (m : ArrayLabel (Fin Q) (Fin g)) (w : Fin ((clauseBase (2*d))^k*(2*d))) : ℤ :=
  if rectActive (k:=k) G w=true ∧
      bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) w.val (rectLabel hd hg vs es w)=c.val ∧
      extendGroup (fun v => vs v t) a x (rectVariable hd w)=true then
    arrayIntegerMode m (fun s => (vs (rectVariable hd w) s,es (rectFactor hd w) s))
  else 0

theorem summand_sum {d k Q g b : ℕ} (hd : 0 < d) (hg : 0 < g)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool)
    (c : Fin b) (m : ArrayLabel (Fin Q) (Fin g)) :
    (∑ w,summand hd hg G hw vs es hCounts t a x c m w)=
      groupMeasurement (scanIncidenceLayout hd hg G hw vs es hCounts) t (extendGroup (fun v => vs v t) a x) c m a := by
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  let X := extendGroup (fun v => vs v t) a x
  rw [groupMeasurement_incidenceSum]
  simp only [Finset.sum_filter]
  let f (j : LiteralIndex G) : ℤ :=
    if L.copy j=c ∧ (L.label j t).1=a then
      arrayIntegerMode m (L.label j)*(if X ((familyIncidences G).variableOf j) then 1 else 0)
    else 0
  let q (w : Fin ((clauseBase (2*d))^k*(2*d))) := summand hd hg G hw vs es hCounts t a x c m w
  have he : ∀ j,f j=q (incidenceSlot (k:=k) hd G hw j).val := by
    intro j
    have hAct : rectActive (k:=k) G (incidenceSlot (k:=k) hd G hw j).val=true :=
      (rectActiveEquiv (k:=k) hd G hw j).prop
    have hCopy : (L.copy j).val=
        bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) (incidenceSlot (k:=k) hd G hw j).val.val
          (rectLabel hd hg vs es (incidenceSlot (k:=k) hd G hw j).val) := rfl
    unfold q summand f
    simp only [hAct,true_and,rectVariable_incidence hd G hw,rectFactor_incidence hd G hw,← hCopy]
    change (if L.copy j=c ∧ (L.label j t).1=a then
      arrayIntegerMode m (L.label j)*(if X ((familyIncidences G).variableOf j) then 1 else 0)
      else 0)=
      (if (L.copy j).val=c.val ∧ X ((familyIncidences G).variableOf j)=true then arrayIntegerMode m (L.label j) else 0)
    simp only [← Fin.ext_iff]
    by_cases hc : L.copy j=c
    · by_cases hv : (L.label j t).1=a
      · simp [hc,hv]
      · have hf : vs ((familyIncidences G).variableOf j) t≠a := hv
        have hx : X ((familyIncidences G).variableOf j)=false := by simp [X,extendGroup,hf]
        simp [hc,hv,hx]
    · simp [hc]
  have hsum : (∑ w,q w)=∑ j,f j := by
    rw [rectSum hd G hw f q he]
    apply sum_congr rfl
    intro w _
    by_cases ha : rectActive (k:=k) G w=true <;> simp [ha,q,summand]
  refine hsum.trans ?_
  apply sum_congr rfl
  intro j _
  by_cases hh : L.copy j=c ∧ (L.label j t).1=a
  · change f j=if L.copy j=c ∧ (L.label j t).1=a then
      arrayIntegerMode m (L.label j)*(if X ((familyIncidences G).variableOf j) then 1 else 0) else 0
    simp [f,hh]
  · change f j=if L.copy j=c ∧ (L.label j t).1=a then
      arrayIntegerMode m (L.label j)*(if X ((familyIncidences G).variableOf j) then 1 else 0) else 0
    simp [f,hh]

end MeasurementMachine

end TruthMines.Core.Complexity.SubexponentialSAT
