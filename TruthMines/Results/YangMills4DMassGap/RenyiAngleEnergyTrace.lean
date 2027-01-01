module

public import TruthMines.Results.YangMills4DMassGap.RenyiAngleOriginalScore
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Trace

/-! # Actual one- and two-energy insertion traces

Apply the existing exact ordered periodic Wilson slab trace theorem.
All unmarked steps have the unit observable, in particular the last
closing step, so its existing summable positive expansion suffices.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.YangMills4DMassGap.RenyiAngle

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open _root_.MeasureTheory Filter Set Finset
open scoped BigOperators InnerProductSpace

noncomputable section

private theorem list_single_prod {M : Type*} [Monoid M] (A B : M) {p j : ℕ} (hj : j<p) :
    (List.ofFn fun i : Fin p => if i.val=j then A else B).prod =
      B^j*A*B^(p-j-1) := by
  induction p generalizing j with
  | zero => omega
  | succ p ih =>
    cases j with
    | zero =>
      rw [List.ofFn_succ,List.prod_cons]
      simp [List.ofFn_const,List.prod_replicate]
    | succ j =>
      rw [List.ofFn_succ,List.prod_cons]
      simp only [Fin.val_zero,Nat.zero_ne_succ,if_false,Fin.val_succ,Nat.succ.injEq]
      rw [ih (by omega : j<p),pow_succ',show p+1-(j+1)-1=p-j-1 by omega]
      simp only [mul_assoc]

private theorem list_double_prod {M : Type*} [Monoid M] (A B : M) {p j : ℕ}
    (hj : 0<j) (hjp : j<p) :
    (List.ofFn fun i : Fin p => if i.val=0 ∨ i.val=j then A else B).prod =
      A*B^(j-1)*A*B^(p-j-1) := by
  cases p with
  | zero => omega
  | succ p =>
    rw [List.ofFn_succ,List.prod_cons]
    have he : (fun i : Fin p => if i.succ.val=0 ∨ i.succ.val=j then A else B) =
        fun i => if i.val=j-1 then A else B := by
      funext i
      have h : i.succ.val=0 ∨ i.succ.val=j ↔ i.val=j-1 := by omega
      rw [h]
    rw [he,list_single_prod A B (by omega : j-1<p)]
    simp only [Fin.val_zero,true_or,if_true,mul_assoc]
    congr 3
    omega

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)] {N p : ℕ} [NeZero p]
local notation "Box" => (Fin.cons p S : Fin 4→ℕ)
local notation "Cfg" => SliceSpace S N
local notation "H" => gaugeFixed (S:=S) (N:=N)

private def markedScoreWord (j : Option (Fin p)) (t : ZMod p) : C(Cfg × Cfg,ℂ) := by
  classical
  exact if t=0 ∨ ∃ i, j=some i ∧ t=ZMod.finEquiv p i then slabScore else 1

private theorem markedScoreWord_gauge (j : Option (Fin p)) (t : ZMod p)
    (g : SliceGaugeGroup (S:=S) (N:=N)) (U V : Cfg) :
    markedScoreWord j t (sliceGauge g U,sliceGauge g V) = markedScoreWord j t (U,V) := by
  unfold markedScoreWord
  split_ifs
  · exact slabScore_gaugeBoth g U V
  · rfl

private theorem finEquiv_val (i : Fin p) : (ZMod.finEquiv p i).val=i.val := by
  cases p with
  | zero => exact Fin.elim0 i
  | succ n => rfl

private theorem finEquiv_zero_iff (i : Fin p) : ZMod.finEquiv p i=0 ↔ i.val=0 := by
  constructor
  · intro h
    rw [← finEquiv_val i,h,ZMod.val_zero]
  · intro h
    apply ZMod.val_injective p
    rw [finEquiv_val i,ZMod.val_zero,h]

private theorem finEquiv_inj_iff (i j : Fin p) :
    ZMod.finEquiv p i=ZMod.finEquiv p j ↔ i.val=j.val := by
  constructor
  · intro h
    exact congrArg Fin.val ((ZMod.finEquiv p).injective h)
  · intro h
    exact congrArg (ZMod.finEquiv p) (Fin.ext h)

private theorem val_neg_one (hp : 1<p) : (-1:ZMod p).val=p-1 := by
  cases p with
  | zero => omega
  | succ n =>
    rw [← finEquiv_last_eq_neg_one n,finEquiv_val]
    rfl

private theorem unit_separated : IsSeparatedSlabObservable (1:C(Cfg × Cfg,ℂ)) := by
  have h : separatedSlabObservable (1:C(Cfg,ℂ)) 1=1 := by ext z; simp [separatedSlabObservable]
  rw [← h]
  exact IsSeparatedSlabObservable.separated _ _

private theorem markedScoreWord_close (hp : 1<p) (j : Option (Fin p))
    (hj : ∀ i, j=some i → i.val+1<p) :
    IsSeparatedSlabObservable (markedScoreWord (S:=S) (N:=N) j (-1)) := by
  have h0 : (-1:ZMod p)≠0 := by
    intro h
    have he := congrArg ZMod.val h
    rw [val_neg_one hp,ZMod.val_zero] at he
    omega
  have hm : ¬∃ i, j=some i ∧ (-1:ZMod p)=ZMod.finEquiv p i := by
    rintro ⟨i,hi,h⟩
    have he := congrArg ZMod.val h
    rw [val_neg_one hp,finEquiv_val] at he
    have := hj i hi
    omega
  simpa only [markedScoreWord,h0,hm,or_self,if_false] using (unit_separated (S:=S) (N:=N))

private theorem ordered_single {b : ℝ} (hb : 0<b) (hp : 1<p) :
    orderedWilsonSlabTransfer (S:=S) (N:=N) b (markedScoreWord none) =
      insertedWilsonSlabTransfer b slabScore * spatialPhysicalWilsonTransfer b ^ (p-1) := by
  unfold orderedWilsonSlabTransfer
  have he (i : Fin p) :
      insertedWilsonSlabTransfer b (markedScoreWord (S:=S) (N:=N) none (ZMod.finEquiv p i)) =
        if i.val=0 then insertedWilsonSlabTransfer b slabScore else spatialPhysicalWilsonTransfer b := by
    simp only [markedScoreWord,Option.none_ne_some,false_and,exists_false,or_false,finEquiv_zero_iff]
    split_ifs
    · rfl
    · exact inserted_unit_transfer hb.le
  simp_rw [he]
  simpa only [pow_zero,one_mul,Nat.sub_zero] using
    (list_single_prod (insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore)
      (spatialPhysicalWilsonTransfer b) (p:=p) (j:=0) (by omega))

private theorem ordered_double {b : ℝ} (hb : 0<b) (j : Fin p)
    (hj : 0<j.val) :
    orderedWilsonSlabTransfer (S:=S) (N:=N) b (markedScoreWord (some j)) =
      insertedWilsonSlabTransfer b slabScore * spatialPhysicalWilsonTransfer b^(j.val-1)*
        insertedWilsonSlabTransfer b slabScore * spatialPhysicalWilsonTransfer b^(p-j.val-1) := by
  unfold orderedWilsonSlabTransfer
  have he (i : Fin p) :
      insertedWilsonSlabTransfer b (markedScoreWord (S:=S) (N:=N) (some j) (ZMod.finEquiv p i)) =
        if i.val=0 ∨ i.val=j.val then insertedWilsonSlabTransfer b slabScore
        else spatialPhysicalWilsonTransfer b := by
    simp only [markedScoreWord,Option.some.injEq,exists_eq_left,finEquiv_zero_iff,finEquiv_inj_iff]
    split_ifs
    · rfl
    · exact inserted_unit_transfer hb.le
  simp_rw [he]
  exact list_double_prod _ _ hj j.isLt

private theorem single_observable [∀ i,NeZero (Box i)] :
    wilsonPeriodicSlabObservable (N:=N) (L:=Box) (markedScoreWord none) =
      fun U=> (originalSlabScore 0 U:ℂ) := by
  funext U
  unfold wilsonPeriodicSlabObservable
  rw [Finset.prod_eq_single (0:ZMod p)]
  · simp [markedScoreWord,slabScore_apply,originalSlabScore_eq]
  · intro t _ ht
    simp [markedScoreWord,ht]
  · simp

private theorem double_observable [∀ i,NeZero (Box i)] (j : Fin p) (hj : 0<j.val) :
    wilsonPeriodicSlabObservable (N:=N) (L:=Box) (markedScoreWord (some j)) =
      fun U => ((originalSlabScore 0 U * originalSlabScore (ZMod.finEquiv p j) U : ℝ):ℂ) := by
  funext U
  let q := ZMod.finEquiv p j
  have hq : q≠0 := by
    intro h
    exact (ne_of_gt hj) ((finEquiv_zero_iff j).mp h)
  unfold wilsonPeriodicSlabObservable
  rw [← Finset.prod_subset (show ({0,q}:Finset (ZMod p))⊆Finset.univ by simp)]
  · simp [markedScoreWord,hq,slabScore_apply,originalSlabScore_eq,Complex.ofReal_mul,q]
  · intro t _ ht
    have h0 : t≠0 := fun h => ht (by simp [h])
    have h1 : t≠q := fun h => ht (by simp [h])
    simp [markedScoreWord,h0,h1,q] at *

/-- The mean insertion of the actual energy kernel equals the genuine
periodic Wilson expectation of the signed one-step action. -/
theorem originalSlabScore_mean_eq [∀ i,NeZero (Box i)] {b : ℝ} (hb : 0<b)
    (hp : 1<p) :
    let T := transfer N S hb.le
    let A := insertedWilsonSlabTransfer b slabScore
    T.mean p 1 A = ((∫ U, originalSlabScore 0 U ∂wilsonMeasure N Box b):ℂ) := by
  intro T A
  have h := wilsonExpectationC_hasSum_orderedWilsonSlabTransfer (N:=N) (L:=Box) hb.le
    (markedScoreWord none) (markedScoreWord_gauge none)
    (markedScoreWord_close hp none (by simp)) T.basis
  rw [ordered_single hb hp, single_observable,← integral_wilsonMeasure_complex,
    integral_complex_ofReal] at h
  have ht : T.op=spatialPhysicalWilsonTransfer b := op_eq N S hb.le
  have hz : T.Z p=partitionFunction N Box b := Z_eq N S hb.le p
  rw [← ht,← hz] at h
  exact (T.hasSum_mean_ordered hp A).unique h

/-- The third and fourth factors are precisely the free periods between
the two width-one energy insertions. The self-adjoint energy operator
identifies this ordered trace with the native Lehmann pair. -/
theorem originalSlabScore_pair_eq [∀ i,NeZero (Box i)] {b : ℝ} (hb : 0<b)
    (j : Fin p) (hj : 0<j.val) (hj' : j.val+1<p) :
    let T := transfer N S hb.le
    let A := insertedWilsonSlabTransfer b slabScore
    T.pair p 1 (j.val-1) A =
      ((∫ U, originalSlabScore 0 U * originalSlabScore (ZMod.finEquiv p j) U
        ∂wilsonMeasure N Box b):ℂ) := by
  intro T A
  have hp : 1<p := by omega
  have h := wilsonExpectationC_hasSum_orderedWilsonSlabTransfer (N:=N) (L:=Box) hb.le
    (markedScoreWord (some j)) (markedScoreWord_gauge (some j))
    (markedScoreWord_close hp (some j) (by intro i hi; injection hi with hi; subst i; exact hj')) T.basis
  rw [ordered_double hb j hj,double_observable j hj,← integral_wilsonMeasure_complex,
    integral_complex_ofReal] at h
  have ht : T.op=spatialPhysicalWilsonTransfer b := op_eq N S hb.le
  have hz : T.Z p=partitionFunction N Box b := Z_eq N S hb.le p
  rw [← ht,← hz] at h
  have hA : star A=A := inserted_slabScore_selfAdjoint hb
  have hmean := T.hasSum_mean_ordered (w:=j.val+1) hj' (A*T.op^(j.val-1)*A)
  rw [show p-(j.val+1)=p-j.val-1 by omega] at hmean
  unfold ThermalTransfer.pair
  change T.insertTrace (p-(2*1+(j.val-1))) (star A*T.op^(j.val-1)*A)/(T.Z p:ℂ)=_
  rw [hA,show 2*1+(j.val-1)=j.val+1 by omega]
  exact hmean.unique h

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
