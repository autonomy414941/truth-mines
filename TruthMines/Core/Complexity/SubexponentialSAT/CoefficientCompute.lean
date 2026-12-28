module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleSearch

/-! Install all fixed magnitude/sign arrays. Their finite contents
depend only on the fixed counting parameters, not on the input
formula, its selected seed, or any prime candidate. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset FiniteStackTM2.Structured BoundedLanguage.Expression

def coeffTmp : Scalar := 230

def fixedLoads : List (Buffer×List ℕ)→Stmt Scalar Buffer
  | [] => .skip
  | (a,xs)::rest => .seq (.primitive (BoundedLanguage.loadFixed a coeffTmp xs)) (fixedLoads rest)

def fixedLoadsCost : List (Buffer×List ℕ)→ℕ
  | [] => 1
  | (_,xs)::rest => 2*xs.length+2+fixedLoadsCost rest

def fixedLoadsBound : List (Buffer×List ℕ)→ℕ
  | [] => 0
  | (_,xs)::rest => max (max xs.length xs.sum) (fixedLoadsBound rest)

theorem list_mem_le_sum (xs : List ℕ) (v : ℕ) (hv : v∈xs) : v≤xs.sum := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl|hv
    · simp
    · have := ih hv; simp; omega

theorem fixedLoadsBound_spec (xs : List (Buffer×List ℕ)) (p : Buffer×List ℕ) (hp : p∈xs) :
    p.2.length≤fixedLoadsBound xs ∧ ∀ v∈p.2,v≤fixedLoadsBound xs := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · refine ⟨by simp [fixedLoadsBound],?_⟩
      intro v hv
      have h := list_mem_le_sum p.2 v hv
      exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
    · have h := ih hp
      exact ⟨h.1.trans (le_max_right _ _),fun v hv => (h.2 v hv).trans (le_max_right _ _)⟩

structure FixedLoadsFrame (xs : List (Buffer×List ℕ)) (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,x≠coeffTmp→N.scalar x=M.scalar x
  array : ∀ a,a∉xs.map Prod.fst→N.array a=M.array a

theorem fixedLoads_run (xs : List (Buffer×List ℕ)) (M : Registers Scalar Buffer) (B : ℕ)
    (h : BoundedLanguage.Bounded B M) (hDistinct : (xs.map Prod.fst).Nodup) (hB : fixedLoadsBound xs≤B) :
    ∃ N,Run B (fixedLoads xs) M N (fixedLoadsCost xs) ∧ BoundedLanguage.Bounded B N ∧
      FixedLoadsFrame xs M N ∧ ∀ p∈xs,N.array p.1=p.2 := by
  induction xs generalizing M with
  | nil => exact ⟨M,Run.skip M,h,⟨fun _ _ => rfl,fun _ _ => rfl⟩,by simp⟩
  | cons p rest ih =>
    rcases p with ⟨a,ys⟩
    have hSpec := fixedLoadsBound_spec ((a,ys)::rest) (a,ys) (by simp)
    obtain ⟨V,hV,hVb,hVA⟩ := BoundedLanguage.loadFixed_exec a coeffTmp ys M B h
      (hSpec.1.trans hB) (fun v hv => (hSpec.2 v hv).trans hB)
    have hND := List.nodup_cons.mp hDistinct
    obtain ⟨N,hN,hNb,hNF,hNA⟩ := ih V hVb hND.2 ((le_max_right _ _).trans hB)
    have hVF (x : Scalar) (hx : x≠coeffTmp) : V.scalar x=M.scalar x :=
      hV.scalar_preserved _ (by simp [BoundedLanguage.loadFixed,BoundedLanguage.Cmd.writesScalar,
        BoundedLanguage.prependFixed_writesScalar a coeffTmp x ys hx.symm])
    have hArr (x : Buffer) (hx : x≠a) : V.array x=M.array x :=
      hV.array_preserved _ (by simp [BoundedLanguage.loadFixed,BoundedLanguage.Cmd.writesArray,
        BoundedLanguage.prependFixed_writesArray a x coeffTmp ys hx.symm,hx.symm])
    refine ⟨N,Run.seq (Run.primitive hV hVb) hN,hNb,?_,?_⟩
    · refine ⟨fun x hx => (hNF.scalar x hx).trans (hVF x hx),?_⟩
      intro x hx
      simp only [List.map_cons,List.mem_cons,not_or] at hx
      exact (hNF.array x hx.2).trans (hArr x hx.1)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact (hNF.array a hND.1).trans hVA
      · exact hNA q hq

noncomputable def coefficientPayload (Q g R : ℕ) (hg : 0<g) : List (Buffer×List ℕ) :=
  [(localMagnitudes,List.ofFn <| fun j => (CoefficientTable.localValue (Q:=Q) hg R j).natAbs),
   (localSigns,List.ofFn <| fun j => negativeBit (CoefficientTable.localValue (Q:=Q) hg R j)),
   (taylorMagnitudes,List.ofFn <| fun j => (CoefficientTable.taylorValue (Q:=Q) hg R j).natAbs),
   (taylorSigns,List.ofFn <| fun j => negativeBit (CoefficientTable.taylorValue (Q:=Q) hg R j)),
   (exceptionMagnitudes,List.ofFn <| fun j => (ExceptionalMachine.value (Q:=Q) hg R j).natAbs),
   (exceptionSigns,List.ofFn <| fun j => negativeBit (ExceptionalMachine.value (Q:=Q) hg R j)),
   (modeMagnitudes,List.ofFn <| fun j => (MeasurementMachine.modeValue (Q:=Q) hg R j).natAbs),
   (modeSigns,List.ofFn <| fun j => negativeBit (MeasurementMachine.modeValue (Q:=Q) hg R j))]

def coefficientBuffers : List Buffer :=
  [localMagnitudes,localSigns,taylorMagnitudes,taylorSigns,exceptionMagnitudes,exceptionSigns,modeMagnitudes,modeSigns]

theorem coefficientPayload_addresses (Q g R : ℕ) (hg : 0<g) :
    (coefficientPayload Q g R hg).map Prod.fst=coefficientBuffers := rfl

structure CoefficientData (Q g R : ℕ) (hg : 0<g) (M : Registers Scalar Buffer) : Prop where
  localMagnitude : ArraySpec (fun j => (CoefficientTable.localValue (Q:=Q) hg R j).natAbs) (M.array localMagnitudes)
  localSign : ArraySpec (fun j => negativeBit (CoefficientTable.localValue (Q:=Q) hg R j)) (M.array localSigns)
  taylorMagnitude : ArraySpec (fun j => (CoefficientTable.taylorValue (Q:=Q) hg R j).natAbs) (M.array taylorMagnitudes)
  taylorSign : ArraySpec (fun j => negativeBit (CoefficientTable.taylorValue (Q:=Q) hg R j)) (M.array taylorSigns)
  exceptionMagnitude : ArraySpec (fun j => (ExceptionalMachine.value (Q:=Q) hg R j).natAbs) (M.array exceptionMagnitudes)
  exceptionSign : ArraySpec (fun j => negativeBit (ExceptionalMachine.value (Q:=Q) hg R j)) (M.array exceptionSigns)
  modeMagnitude : ArraySpec (fun j => (MeasurementMachine.modeValue (Q:=Q) hg R j).natAbs) (M.array modeMagnitudes)
  modeSign : ArraySpec (fun j => negativeBit (MeasurementMachine.modeValue (Q:=Q) hg R j)) (M.array modeSigns)

theorem ofFn_spec {n : ℕ} (f : Fin n→ℕ) : ArraySpec f (List.ofFn f) := by
  refine ⟨by simp,?_⟩
  intro i
  have h : i.val<(List.ofFn f).length := by simp
  rw [List.getElem?_eq_getElem h,Option.getD_some,List.getElem_ofFn]

noncomputable def coefficientCompute (Q g R : ℕ) (hg : 0<g) : Stmt Scalar Buffer :=
  fixedLoads (coefficientPayload Q g R hg)

theorem coefficientCompute_run {Q g R B : ℕ} (hg : 0<g) (M : Registers Scalar Buffer)
    (hM : BoundedLanguage.Bounded B M) (hB : fixedLoadsBound (coefficientPayload Q g R hg)≤B) :
    ∃ N,Run B (coefficientCompute Q g R hg) M N (fixedLoadsCost (coefficientPayload Q g R hg)) ∧
      BoundedLanguage.Bounded B N ∧ (∀ x,x≠coeffTmp→N.scalar x=M.scalar x) ∧
      (∀ a,a∉coefficientBuffers→N.array a=M.array a) ∧ CoefficientData Q g R hg N := by
  obtain ⟨N,hN,hNb,hNF,hNA⟩ := fixedLoads_run (coefficientPayload Q g R hg) M B hM
    (by rw [coefficientPayload_addresses]; decide) hB
  refine ⟨N,hN,hNb,hNF.scalar,fun a ha => hNF.array a (by rwa [coefficientPayload_addresses]),?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hNA (localMagnitudes,List.ofFn (fun j => (CoefficientTable.localValue (Q:=Q) hg R j).natAbs)) (by simp [coefficientPayload])]; exact ofFn_spec _
  · rw [hNA (localSigns,List.ofFn (fun j => negativeBit (CoefficientTable.localValue (Q:=Q) hg R j))) (by simp [coefficientPayload])]; exact ofFn_spec _
  · rw [hNA (taylorMagnitudes,List.ofFn (fun j => (CoefficientTable.taylorValue (Q:=Q) hg R j).natAbs)) (by simp [coefficientPayload])]; exact ofFn_spec _
  · rw [hNA (taylorSigns,List.ofFn (fun j => negativeBit (CoefficientTable.taylorValue (Q:=Q) hg R j))) (by simp [coefficientPayload])]; exact ofFn_spec _
  · rw [hNA (exceptionMagnitudes,List.ofFn (fun j => (ExceptionalMachine.value (Q:=Q) hg R j).natAbs)) (by simp [coefficientPayload])]; exact ofFn_spec _
  · rw [hNA (exceptionSigns,List.ofFn (fun j => negativeBit (ExceptionalMachine.value (Q:=Q) hg R j))) (by simp [coefficientPayload])]; exact ofFn_spec _
  · rw [hNA (modeMagnitudes,List.ofFn (fun j => (MeasurementMachine.modeValue (Q:=Q) hg R j).natAbs)) (by simp [coefficientPayload])]; exact ofFn_spec _
  · rw [hNA (modeSigns,List.ofFn (fun j => negativeBit (MeasurementMachine.modeValue (Q:=Q) hg R j))) (by simp [coefficientPayload])]; exact ofFn_spec _

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
