module

public import TruthMines.Core.Complexity.SubexponentialSAT.AssignmentEnvelope

/-! A polynomial prefactor for all computations within each leaf
enumeration layer. The exponential factors are exactly the bounded
support pairs, actual independent group assignments, and the complete
measurement tuple space already analyzed mathematically. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial GroupLabel
open scoped Classical

structure LeafRuntimeSizes {d k Q g b : ℕ} (C : Context d k Q g b) (R J B : ℕ) : Prop where
  span : (clauseBase (2*d))^k*(2*d)≤B
  factors : (clauseBase (2*d))^k≤B
  variables' : d≤B
  copies' : b≤B
  order : J≤B
  measure : measureWordSize g Q b R≤B

theorem absorbConst (a n : ℕ) (hn : 0<n) : a≤a*n :=
  Nat.le_mul_of_pos_right _ hn

theorem affine_factor_le (a b c n : ℕ) (hn : 0<n) :
    a+b*n+c≤(a+b+c)*n := by
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (absorbConst a n hn) le_rfl) (absorbConst c n hn)

theorem constantCost_le (s : Scalar) {m n : ℕ} (h : m≤n) :
    constantCost s m≤constantCost s n := by unfold constantCost; gcongr

theorem productCost_le {m n : ℕ} (h : m≤n) : productCost m≤productCost n := by unfold productCost; gcongr

theorem sumCost_le (a b : Buffer) {m n : ℕ} (h : m≤n) : sumCost a b m≤sumCost a b n := by unfold sumCost; gcongr

theorem radixInitCost_le (r : RadixMachine.Roles Scalar) (len cap : Scalar) (q : ℕ) {m n : ℕ} (h : m≤n) :
    RadixMachine.initCost (A:=Buffer) r len cap q m≤RadixMachine.initCost (A:=Buffer) r len cap q n := by
  unfold RadixMachine.initCost
  gcongr

noncomputable def groupEnvelopeAt (Q g R E t a B : ℕ) : ℕ :=
  (setManyCost (groupSumSetup g t a)+constantCost groupZero B+
    RadixMachine.initCost (A:=Buffer) groupEnumRoles groupEnumLen groupEnumLen 2 B)+
    (assignmentEnvelope Q g R E B+13*B+5)+(1+productCost B)

noncomputable def groupEnvelope (Q g R E B : ℕ) : ℕ :=
  (range Q).sup fun t => (range g).sup fun a => groupEnvelopeAt Q g R E t a B

theorem groupEnvelope_poly (Q g R E : ℕ) : PolyBound (groupEnvelope Q g R E) := by
  unfold groupEnvelope
  apply PolyBound.sup
  intro t _
  apply PolyBound.sup
  intro a _
  unfold groupEnvelopeAt constantCost RadixMachine.initCost productCost
  repeat' first
    | exact assignmentEnvelope_poly Q g R E
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul

theorem measurementGroupCost_le_envelope {Q g R t E K FC d b m J a B : ℕ}
    (ht : t<Q) (ha : a<g) (hK : K≤B) (hf : FC≤B) (hd : d≤B) (hb : b≤B) (hm : m≤B) (hJ : J≤B) :
    measurementGroupCost Q g R t E K FC d b m J a≤groupEnvelope Q g R E B*2^m := by
  let init := setManyCost (groupSumSetup g t a)+constantCost groupZero B+
    RadixMachine.initCost (A:=Buffer) groupEnumRoles groupEnumLen groupEnumLen 2 B
  let step := assignmentEnvelope Q g R E B+13*B+5
  let tail := 1+productCost B
  have hInit := radixInitCost_le groupEnumRoles groupEnumLen groupEnumLen 2 hm
  have hAssign := assignmentStep_le_envelope ht hK hf hd hb hm hJ (Q:=Q) (g:=g) (R:=R) (E:=E)
  have hPoly : init+step+tail≤groupEnvelope Q g R E B := by
    change groupEnvelopeAt Q g R E t a B≤groupEnvelope Q g R E B
    exact (le_sup (f:=fun a => groupEnvelopeAt Q g R E t a B) (mem_range.mpr ha)).trans
      (le_sup (f:=fun t => (range g).sup fun a => groupEnvelopeAt Q g R E t a B) (mem_range.mpr ht))
  calc
    _ ≤ init+step*2^m+tail := by
      unfold measurementGroupCost groupSumCost groupEnumCost
      dsimp only [init,step,tail]
      have hConst := constantCost_le groupZero hJ
      have hProd := productCost_le hJ
      have hStep : assignmentStepCost Q g R t E K FC d b m J+13*m+5≤assignmentEnvelope Q g R E B+13*B+5 := by omega
      have hMul := Nat.mul_le_mul_right (2^m) hStep
      omega
    _ ≤ (init+step+tail)*2^m := affine_factor_le _ _ _ _ (by positivity)
    _ ≤ _ := Nat.mul_le_mul_right _ hPoly

theorem groupAssignmentCount_eq_sum {d k Q g b : ℕ} (C : Context d k Q g b) (t : Fin Q) :
    groupAssignmentCount C.L t=∑ a : Fin g,2^(groupSize C t a) := by
  unfold groupAssignmentCount
  apply sum_congr rfl
  intro a _
  congr 1
  exact groupCard_eq C.hd C.hg C.vs t a

theorem groupAssignmentCount_ge {d k Q g b : ℕ} (C : Context d k Q g b) (t : Fin Q) (a : Fin g) :
    2^(groupSize C t a)≤groupAssignmentCount C.L t := by
  rw [groupAssignmentCount_eq_sum]
  exact single_le_sum (f:=fun a => 2^(groupSize C t a)) (fun _ _ => Nat.zero_le _) (mem_univ a)

theorem groupAssignmentCount_pos {d k Q g b : ℕ} (C : Context d k Q g b) (t : Fin Q) :
    0<groupAssignmentCount C.L t :=
  (pow_pos (by decide : 0<(2:ℕ)) _).trans_le (groupAssignmentCount_ge C t ⟨0,C.hg⟩)

noncomputable def measurementStepEnvelope (Q g R E B : ℕ) : ℕ :=
  constantCost one B+groupEnvelope Q g R E B*g+1+sumCost measurementSum measurementProduct B

theorem measurementStepEnvelope_poly (Q g R E : ℕ) : PolyBound (measurementStepEnvelope Q g R E) := by
  unfold measurementStepEnvelope constantCost sumCost
  repeat' first
    | exact groupEnvelope_poly Q g R E
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul

theorem measurementStep_le_envelope {d k Q g b R J B : ℕ} {C : Context d k Q g b}
    (F : SupportSpec C R) (h : LeafRuntimeSizes C R J B) :
    measurementStepCost F J≤measurementStepEnvelope Q g R (exceptionalModes (Fin g) Q R).card B*groupAssignmentCount C.L F.t := by
  let E := (exceptionalModes (Fin g) Q R).card
  let n := groupAssignmentCount C.L F.t
  have hn : 0<n := groupAssignmentCount_pos C F.t
  have hEach (a : Fin g) : measurementGroupCost Q g R F.t.val E ((clauseBase (2*d))^k*(2*d)) ((clauseBase (2*d))^k)
      d b (groupSize C F.t a) J a.val≤groupEnvelope Q g R E B*n :=
    (measurementGroupCost_le_envelope F.t.isLt a.isLt h.span h.factors h.variables' h.copies'
      ((groupSize_le C F.t a).trans h.variables') h.order).trans (Nat.mul_le_mul_left _ (groupAssignmentCount_ge C F.t a))
  have hSup : (univ : Finset (Fin g)).sup (fun a => measurementGroupCost Q g R F.t.val E ((clauseBase (2*d))^k*(2*d))
      ((clauseBase (2*d))^k) d b (groupSize C F.t a) J a.val)≤groupEnvelope Q g R E B*n :=
    Finset.sup_le fun a _ => hEach a
  have hMul := Nat.mul_le_mul_right g hSup
  have hConst := constantCost_le one h.order
  have hSum := sumCost_le measurementSum measurementProduct h.order
  calc
    _ ≤ constantCost one B+(groupEnvelope Q g R E B*n)*g+1+sumCost measurementSum measurementProduct B := by
      unfold measurementStepCost measurementComputeCost measurementLoopCost
      dsimp only [SupportSpec.measureSpec]
      dsimp only [E] at hMul ⊢
      omega
    _ = constantCost one B+(groupEnvelope Q g R E B*g)*n+(1+sumCost measurementSum measurementProduct B) := by ring
    _ ≤ _ := by
      simpa only [measurementStepEnvelope,Nat.add_assoc] using affine_factor_le (constantCost one B)
        (groupEnvelope Q g R E B*g) (1+sumCost measurementSum measurementProduct B) n hn

theorem measurementCount_eq_power (g Q b R : ℕ) :
    Fintype.card (Fin g→GroupMeasurements (Fin g) Q b R)=(measureRadix g Q)^(measureWordSize g Q b R) := by
  rw [card_all_groupMeasurements]
  unfold measureRadix measureWordSize
  simp only [ArrayLabel,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  congr 1
  ring

theorem measurementCount_pos (g Q b R : ℕ) :
    0<Fintype.card (Fin g→GroupMeasurements (Fin g) Q b R) := by
  rw [measurementCount_eq_power]
  unfold measureRadix
  positivity

noncomputable def supportEnvelope (Q g R E B : ℕ) : ℕ :=
  (setManyCost (measurementEnumSetup g E)+constantCost measurementZero B+
    RadixMachine.initCost (A:=Buffer) measurementEnumRoles measurementEnumLen measurementEnumLen (measureRadix g Q) B)+
    (measurementStepEnvelope Q g R E B+13*B+5)+1

theorem supportEnvelope_poly (Q g R E : ℕ) : PolyBound (supportEnvelope Q g R E) := by
  unfold supportEnvelope constantCost RadixMachine.initCost
  repeat' first
    | exact measurementStepEnvelope_poly Q g R E
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul

theorem supportEvaluate_le_envelope {d k Q g b R J B : ℕ} {C : Context d k Q g b}
    (F : SupportSpec C R) (h : LeafRuntimeSizes C R J B) :
    supportEvaluateCost F J≤supportEnvelope Q g R (exceptionalModes (Fin g) Q R).card B*
      (Fintype.card (Fin g→GroupMeasurements (Fin g) Q b R)*groupAssignmentCount C.L F.t) := by
  let E := (exceptionalModes (Fin g) Q R).card
  let L := measureWordSize g Q b R
  let Y := Fintype.card (Fin g→GroupMeasurements (Fin g) Q b R)
  let A := groupAssignmentCount C.L F.t
  let init := setManyCost (measurementEnumSetup g E)+constantCost measurementZero B+
    RadixMachine.initCost (A:=Buffer) measurementEnumRoles measurementEnumLen measurementEnumLen (measureRadix g Q) B
  have hA : 0<A := groupAssignmentCount_pos C F.t
  have hY : 0<Y := measurementCount_pos _ _ _ _
  have hStep := measurementStep_le_envelope F h
  have hStep' : measurementStepCost F J+13*L+5≤(measurementStepEnvelope Q g R E B+13*B+5)*A := by
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add hStep ((Nat.mul_le_mul_left 13 h.measure).trans (absorbConst _ _ hA))) (absorbConst _ _ hA)
  have hInit := radixInitCost_le measurementEnumRoles measurementEnumLen measurementEnumLen (measureRadix g Q) h.measure
  have hConst := constantCost_le measurementZero h.order
  calc
    _ ≤ init+(measurementStepEnvelope Q g R E B+13*B+5)*A*Y+1 := by
      unfold supportEvaluateCost measurementEnumCost
      rw [← measurementCount_eq_power]
      have hMul := Nat.mul_le_mul_right Y hStep'
      dsimp only [init,E,L,Y,A] at *
      omega
    _ = init+(measurementStepEnvelope Q g R E B+13*B+5)*(Y*A)+1 := by ring
    _ ≤ _ := affine_factor_le _ _ _ _ (by positivity)

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
