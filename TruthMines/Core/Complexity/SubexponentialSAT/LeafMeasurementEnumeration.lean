module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafMeasurementStep

/-! Traverse every exceptional-measurement word and sum the complete
group product. The physical radix buffer is the measurement array
itself, so no extra oracle or decoding operation runs in the machine. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial BigOperators Classical

theorem measurement_enum_ne {s : Scalar} (hs : 93<s.val) : ∀ j : Fin 9,measurementEnumRoles j≠s := by
  intro j he
  have hj : (measurementEnumRoles j).val≤92 := by fin_cases j <;> decide
  rw [he] at hj
  omega

theorem base_measurement_frame {M N : Registers Scalar Buffer}
    (h : RadixMachine.SamePayload measurementEnumRoles measurements M N) : BaseFrame M N := by
  refine ⟨?_,?_⟩
  · intro s hs
    apply h.1
    simp only [baseScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro a ha
    exact h.2 a ((baseArray_ne (by decide : measurements∉baseArrays) a ha).symm)

theorem SupportRunning.afterMeasurement {d k Q g b R p J B : ℕ} [Fact p.Prime] {C : Context d k Q g b}
    {F : SupportSpec C R} {P : Polynomial (ZMod p)} {M N : Registers Scalar Buffer}
    (h : SupportRunning F p J B P M) (hN : BoundedLanguage.Bounded B N)
    (hf : RadixMachine.SamePayload measurementEnumRoles measurements M N) : SupportRunning F p J B P N := by
  refine ⟨h.base.reframe hN (base_measurement_frame hf),?_,?_,?_,?_,?_,?_⟩
  · simpa [hf.2 groupCountTable (by decide)] using h.counts
  · exact (hf.2 support (by decide)).trans h.support'
  · simpa [hf.2 assignment (by decide)] using h.assignmentLength
  · simpa [hf.2 assignment (by decide)] using h.assignmentBits
  · simpa [hf.2 measurementSum (by decide)] using h.sum
  · intro a ha
    have hn : measurements≠a := by
      simp only [measurementWork,groupWork,assignmentScratch,groupScratch,scratchBuffers,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|((rfl|rfl|rfl)|(rfl|rfl))|rfl <;> decide
    exact (h.work a ha).reframe (hf.2 a hn)

structure MeasurementEnumFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,93<s.val→N.scalar s=M.scalar s
  array : ∀ a,a≠measurements→a∉measurementWritten→N.array a=M.array a

def measurementEnum (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  RadixMachine.visitExpr measurementEnumRoles measurements measurementEnumLen (by decide) (measurementStep Q g R t E)

noncomputable def measurementEnumCost {d k Q g b R : ℕ} {C : Context d k Q g b} (F : SupportSpec C R) (J : ℕ) : ℕ :=
  (measurementStepCost F J+13*measureWordSize g Q b R+5)*(measureRadix g Q)^(measureWordSize g Q b R)+1

theorem measurementEnum_run {d k Q g b R p J B : ℕ} [Fact p.Prime] {C : Context d k Q g b}
    (F : SupportSpec C R) (M : Registers Scalar Buffer) (h : SupportRunning F p J B 0 M)
    (hReady : RadixMachine.Ready measurementEnumRoles measurements measurementEnumLen B (measureRadix g Q)
      (measureWordSize g Q b R) (measureWordSize g Q b R) (List.replicate (measureWordSize g Q b R) 0) M) :
    ∃ N u,u≤measurementEnumCost F J ∧ Run B (measurementEnum Q g R F.t.val (exceptionalModes (Fin g) Q R).card) M N u ∧
      SupportRunning F p J B (ringGroupedSum (S:=ZMod p) (familyIncidences C.G) C.L R F.t F.H F.U) N ∧ MeasurementEnumFrame M N := by
  let E := (exceptionalModes (Fin g) Q R).card
  let m := measureWordSize g Q b R
  let q := measureRadix g Q
  let P (hist : List (List ℕ)) (N : Registers Scalar Buffer) : Prop :=
    SupportRunning F p J B ((hist.map (measurementWordContribution F p)).sum) N ∧ MeasurementEnumFrame M N
  have hStable (hist : List (List ℕ)) (V W : Registers Scalar Buffer)
      (hf : RadixMachine.SamePayload measurementEnumRoles measurements V W) (hW : BoundedLanguage.Bounded B W) (hV : P hist V) : P hist W :=
    ⟨hV.1.afterMeasurement hW hf,⟨fun s hs => (hf.1 s (measurement_enum_ne hs)).trans (hV.2.scalar s hs),
      fun a h1 h2 => (hf.2 a h1.symm).trans (hV.2.array a h1 h2)⟩⟩
  have hStep (hist : List (List ℕ)) (xs : List ℕ) (V : Registers Scalar Buffer)
      (hr : RadixMachine.Ready measurementEnumRoles measurements measurementEnumLen B q m m xs V) (hV : P hist V) :
      ∃ N u,u≤measurementStepCost F J ∧ Run B (measurementStep Q g R F.t.val E) V N u ∧
        RadixMachine.Ready measurementEnumRoles measurements measurementEnumLen B q m m xs N ∧ P (xs::hist) N := by
    obtain ⟨N,u,hu,hN,hND,hF⟩ := measurementStep_run F _ V xs hV.1 hr
    refine ⟨N,u,hu,hN,measurementReady_frame hr hND.base.bounded hF,?_⟩
    refine ⟨?_,⟨fun s hs => (hF.scalar s (by omega)).trans (hV.2.scalar s hs),
      fun a h1 h2 => (hF.array a h2).trans (hV.2.array a h1 h2)⟩⟩
    simpa [List.map_cons,List.sum_cons,add_comm] using hND
  have hmB : m≤B := by simpa only [m,←hReady.length_reg] using h.base.bounded.scalar measurementEnumLen
  have hq : 1<q := by
    have hD : 0<(g*g)^Q := by have := C.hg; positivity
    dsimp [q,measureRadix]
    omega
  have hStart : P [] M := ⟨h,⟨fun _ _ => rfl,fun _ _ _ => rfl⟩⟩
  obtain ⟨N,l,u,hnd,hset,hu,hN,hNb,hNP⟩ := RadixMachine.visitExpr_all_framed measurementEnumRoles measurements measurementEnumLen
    (by decide) B q m m (measurementStepCost F J) hq hmB (measurementStep Q g R F.t.val E) P hStable hStep M hReady hStart
  have hCard : (validRadixWords q m m).card≤q^m := validRadixWords_card_le _ _ _
  have hu' := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hCard) 1)
  have he : (l.reverse.map (measurementWordContribution F p)).sum=
      ringGroupedSum (S:=ZMod p) (familyIncidences C.G) C.L R F.t F.H F.U := by
    have hn : l.reverse.Nodup := List.nodup_reverse.mpr hnd
    rw [←List.sum_toFinset _ hn,List.toFinset_reverse,hset,measurementWordContribution_sum]
  have hPN := hNP.1
  change SupportRunning F p J B ((l.reverse.map (measurementWordContribution F p)).sum) N at hPN
  rw [he] at hPN
  exact ⟨N,u,hu',hN,hPN,hNP.2⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
