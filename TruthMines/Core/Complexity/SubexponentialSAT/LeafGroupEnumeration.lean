module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafAssignmentStep

/-! Exhaust the exact group-cardinality binary words and sum only actual
admissible assignments with equal exceptional measurements. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial BigOperators Classical

noncomputable def groupContribution {d k Q g b R : ℕ} {C : Context d k Q g b} (F : GroupSpec C R)
    (p : ℕ) : Polynomial (ZMod p) :=
  ∑ x∈univ.filter (fun x => groupMeasurements C.L R F.t F.a x=F.y F.a ∧ groupAdmissible C.L F.t F.H F.a x),
    ringGroupProduct (S:=ZMod p) (familyIncidences C.G) C.L R F.t F.U F.a x F.y

theorem assignmentFactor_sum {d k Q g b R p : ℕ} {C : Context d k Q g b} (F : GroupSpec C R) :
    (∑ xs∈validRadixWords 2 (groupSize C F.t F.a) (groupSize C F.t F.a),assignmentFactor F p xs)=groupContribution F p := by
  unfold groupContribution
  rw [sum_filter]
  let e := groupWordEquiv C F.t F.a
  let f (x : GroupVariables (fun v => C.vs v F.t) F.a→Bool) : Polynomial (ZMod p) :=
    if groupAdmissible C.L F.t F.H F.a x ∧ groupMeasurements C.L R F.t F.a x=F.y F.a then
      ringGroupProduct (S:=ZMod p) (familyIncidences C.G) C.L R F.t F.U F.a x F.y
    else 0
  have he : (∑ xs∈validRadixWords 2 (groupSize C F.t F.a) (groupSize C F.t F.a),assignmentFactor F p xs)=∑ x,f x :=
    sum_assignmentWords e f
  rw [he]
  apply sum_congr rfl
  intro x _
  by_cases h1 : groupAdmissible C.L F.t F.H F.a x <;>
    by_cases h2 : groupMeasurements C.L R F.t F.a x=F.y F.a <;> simp [f,h1,h2]

theorem enum_scalar_ne {s : Scalar} (hs : 82<s.val) : ∀ i : Fin 9,groupEnumRoles i≠s := by
  intro j he
  have hh : (groupEnumRoles j).val≤72 := by fin_cases j <;> decide
  rw [he] at hh
  omega

theorem base_enum_frame {M N : Registers Scalar Buffer}
    (h : RadixMachine.SamePayload groupEnumRoles groupDigits M N) : BaseFrame M N := by
  refine ⟨?_,?_⟩
  · intro s hs
    apply h.1
    simp only [baseScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro a ha
    exact h.2 a ((baseArray_ne (by decide : groupDigits∉baseArrays) a ha).symm)

theorem GroupRunning.afterEnum {d k Q g b R p J B : ℕ} [Fact p.Prime] {C : Context d k Q g b}
    {F : GroupSpec C R} {P : Polynomial (ZMod p)} {M N : Registers Scalar Buffer}
    (h : GroupRunning F p J B P M) (hN : BoundedLanguage.Bounded B N)
    (hf : RadixMachine.SamePayload groupEnumRoles groupDigits M N) : GroupRunning F p J B P N := by
  refine ⟨h.base.reframe hN (base_enum_frame hf),?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hf.1 group (by decide)).trans h.group'
  · exact (hf.2 support (by decide)).trans h.support'
  · simpa [hf.2 measurements (by decide)] using h.measure'
  · simpa [hf.2 assignment (by decide)] using h.assignmentLength
  · simpa [hf.2 assignment (by decide)] using h.assignmentBits
  · simpa [hf.2 groupSum (by decide)] using h.sum
  · intro a ha
    have hn : groupDigits≠a := by
      simp only [assignmentScratch,groupScratch,scratchBuffers,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with ((rfl|rfl|rfl)|(rfl|rfl))|rfl <;> decide
    exact (h.scratch a ha).reframe (hf.2 a hn)

structure GroupEnumFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,82<s.val→N.scalar s=M.scalar s
  array : ∀ a,a≠groupDigits→a∉assignmentWritten→N.array a=M.array a

def groupEnum (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  RadixMachine.visitExpr groupEnumRoles groupDigits groupEnumLen (by decide) (assignmentStep Q g R t E)

def groupEnumCost (Q g R t E K FC d b m J : ℕ) : ℕ :=
  (assignmentStepCost Q g R t E K FC d b m J+13*m+5)*2^m+1

theorem groupEnum_run {d k Q g b R p J B : ℕ} [Fact p.Prime] {C : Context d k Q g b}
    (F : GroupSpec C R) (M : Registers Scalar Buffer) (h : GroupRunning F p J B 0 M)
    (hReady : RadixMachine.Ready groupEnumRoles groupDigits groupEnumLen B 2 (groupSize C F.t F.a) (groupSize C F.t F.a)
      (List.replicate (groupSize C F.t F.a) 0) M) :
    let K := (clauseBase (2*d))^k*(2*d)
    let FC := (clauseBase (2*d))^k
    let E := (exceptionalModes (Fin g) Q R).card
    let m := groupSize C F.t F.a
    ∃ N u,u≤groupEnumCost Q g R F.t.val E K FC d b m J ∧
      Run B (groupEnum Q g R F.t.val E) M N u ∧ GroupRunning F p J B (groupContribution F p) N ∧ GroupEnumFrame M N := by
  dsimp only
  let K := (clauseBase (2*d))^k*(2*d)
  let FC := (clauseBase (2*d))^k
  let E := (exceptionalModes (Fin g) Q R).card
  let m := groupSize C F.t F.a
  let P (hist : List (List ℕ)) (N : Registers Scalar Buffer) : Prop :=
    GroupRunning F p J B ((hist.map (assignmentFactor F p)).sum) N ∧ GroupEnumFrame M N
  have hStable (hist : List (List ℕ)) (V W : Registers Scalar Buffer)
      (hf : RadixMachine.SamePayload groupEnumRoles groupDigits V W) (hW : BoundedLanguage.Bounded B W) (hV : P hist V) : P hist W :=
    ⟨hV.1.afterEnum hW hf,⟨fun s hs => (hf.1 s (enum_scalar_ne hs)).trans (hV.2.scalar s hs),
      fun a h1 h2 => (hf.2 a h1.symm).trans (hV.2.array a h1 h2)⟩⟩
  have hStep (hist : List (List ℕ)) (xs : List ℕ) (V : Registers Scalar Buffer)
      (hr : RadixMachine.Ready groupEnumRoles groupDigits groupEnumLen B 2 m m xs V) (hV : P hist V) :
      ∃ N u,u≤assignmentStepCost Q g R F.t.val E K FC d b m J ∧ Run B (assignmentStep Q g R F.t.val E) V N u ∧
        RadixMachine.Ready groupEnumRoles groupDigits groupEnumLen B 2 m m xs N ∧ P (xs::hist) N := by
    obtain ⟨N,u,hu,hN,hND,hF⟩ := assignmentStep_run F _ V xs hV.1 hr
    refine ⟨N,u,hu,hN,assignment_frame_ready hr hND.base.bounded hF,?_⟩
    refine ⟨?_,⟨fun s hs => (hF.scalar s (Or.inr hs)).trans (hV.2.scalar s hs),
      fun a h1 h2 => (hF.array a h2).trans (hV.2.array a h1 h2)⟩⟩
    simpa [List.map_cons,List.sum_cons,add_comm] using hND
  have hmB : m≤B := by simpa only [m,←hReady.length_reg] using h.base.bounded.scalar groupEnumLen
  have hStart : P [] M := ⟨h,⟨fun _ _ => rfl,fun _ _ _ => rfl⟩⟩
  obtain ⟨N,l,u,hnd,hset,hu,hN,hNb,hNP⟩ := RadixMachine.visitExpr_all_framed groupEnumRoles groupDigits groupEnumLen
    (by decide) B 2 m m (assignmentStepCost Q g R F.t.val E K FC d b m J) (by decide) hmB
    (assignmentStep Q g R F.t.val E) P hStable hStep M hReady hStart
  have hCard : (validRadixWords 2 m m).card≤2^m := validRadixWords_card_le _ _ _
  have hu' := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hCard) 1)
  have he : (l.reverse.map (assignmentFactor F p)).sum=groupContribution F p := by
    have hn : l.reverse.Nodup := List.nodup_reverse.mpr hnd
    rw [←List.sum_toFinset _ hn,List.toFinset_reverse,hset,assignmentFactor_sum]
  refine ⟨N,u,hu',hN,?_,hNP.2⟩
  have hPN := hNP.1
  change GroupRunning F p J B ((l.reverse.map (assignmentFactor F p)).sum) N at hPN
  rwa [he] at hPN

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
