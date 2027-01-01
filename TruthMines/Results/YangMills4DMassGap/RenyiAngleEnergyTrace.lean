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
      simp only [Fin.val_zero,Fin.val_succ,Nat.succ.injEq]
      rw [ite_eq_right (by omega : ¬0=j+1),ih (by omega : j<p),pow_succ',show p+1-(j+1)-1=p-j-1 by omega]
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
      have h : i.succ.val=0 ∨ i.succ.val=j ↔ i.val=j-1 := by
        simp only [Fin.val_succ]
        omega
      simp only [h]
    rw [he,list_single_prod A B (by omega : j-1<p)]
    simp only [Fin.val_zero,true_or,ite_true,mul_assoc]
    rw [show p-(j-1)-1=p+1-j-1 by omega]

private theorem mean_eq_of_ordered_sum {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H']
    (T : ThermalTransfer H') {p w : ℕ} (hw : w<p)
    (A B : H'→L[ℂ]H') (Z : ℝ) (x : ℂ)
    (hB : B=A*T.op^(p-w)) (hZ : Z=T.Z p)
    (hs : HasSum (fun i=>⟪T.basis i,B (T.basis i)⟫_ℂ/(Z:ℂ)) x) :
    T.mean p w A=x := by
  subst B Z
  exact (T.hasSum_mean_ordered hw A).unique hs

private theorem pair_eq_mean_width_one {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H']
    (T : ThermalTransfer H') (p j : ℕ) (hj : 0<j)
    (A : H'→L[ℂ]H') (hA : star A=A) :
    T.pair p 1 (j-1) A=T.mean p (j+1) (A*T.op^(j-1)*A) := by
  unfold ThermalTransfer.mean ThermalTransfer.pair
  rw [hA,show 2*1+(j-1)=j+1 by omega]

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

omit [∀ j,NeZero (S j)] in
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
  simpa only [markedScoreWord,h0,hm,or_self,ite_false] using (unit_separated (S:=S) (N:=N))

private theorem ordered_single {b : ℝ} (hb : 0<b) (hp : 1<p) :
    orderedWilsonSlabTransfer (S:=S) (N:=N) (r:=p) b (markedScoreWord none) =
      insertedWilsonSlabTransfer b slabScore * spatialPhysicalWilsonTransfer b ^ (p-1) := by
  unfold orderedWilsonSlabTransfer
  have he (i : Fin p) :
      insertedWilsonSlabTransfer b (markedScoreWord (S:=S) (N:=N) none (ZMod.finEquiv p i)) =
        if i.val=0 then insertedWilsonSlabTransfer b slabScore else spatialPhysicalWilsonTransfer b := by
    have hm : ((ZMod.finEquiv p i=0) ∨ ∃ k : Fin p, (none : Option (Fin p))=some k ∧
        ZMod.finEquiv p i=ZMod.finEquiv p k) ↔ i.val=0 := by
      simp
    simp only [markedScoreWord,hm]
    split_ifs
    · rfl
    · exact inserted_unit_transfer (S:=S) (N:=N) hb.le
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
    have hm : ((ZMod.finEquiv p i=0) ∨ ∃ k, some j=some k ∧ ZMod.finEquiv p i=ZMod.finEquiv p k) ↔
        (i.val=0 ∨ i.val=j.val) := by
      simp only [Option.some.injEq,finEquiv_zero_iff,finEquiv_inj_iff]
      constructor
      · rintro (h|⟨k,rfl,h⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h|h)
        · exact Or.inl h
        · exact Or.inr ⟨j,rfl,h⟩
    simp only [markedScoreWord,hm]
    split_ifs
    · rfl
    · exact inserted_unit_transfer (S:=S) (N:=N) hb.le
  simp_rw [he]
  exact list_double_prod _ _ hj j.isLt

private def originalMarkedScore (j : Option (Fin p)) (U : GaugeConfig N Box) (t : ZMod p) : ℂ :=
  markedScoreWord (S:=S) (N:=N) j t
    (spatialSliceAt (L:=Box) U t, sliceGauge (S:=S) (N:=N) (temporalVertexFieldAt (L:=Box) U t)
      (spatialSliceAt (L:=Box) U (t+(1:ZMod p))))

private theorem originalMarkedScore_marked (j : Option (Fin p)) (U : GaugeConfig N Box)
    (t : ZMod p) (h : t=0 ∨ ∃ i, j=some i ∧ t=ZMod.finEquiv p i) :
    originalMarkedScore j U t = (originalSlabScore t U:ℂ) := by
  unfold originalMarkedScore markedScoreWord
  rw [ite_eq_left h,slabScore_apply,originalSlabScore_eq]

private theorem originalMarkedScore_unmarked (j : Option (Fin p)) (U : GaugeConfig N Box)
    (t : ZMod p) (h : ¬(t=0 ∨ ∃ i, j=some i ∧ t=ZMod.finEquiv p i)) :
    originalMarkedScore j U t = 1 := by
  unfold originalMarkedScore markedScoreWord
  rw [ite_eq_right h]
  rfl

private theorem single_observable [∀ i,NeZero (Box i)] :
    wilsonPeriodicSlabObservable (N:=N) (L:=Box) (markedScoreWord none) =
      fun U=> (originalSlabScore 0 U:ℂ) := by
  funext U
  change (∏ t : ZMod p, originalMarkedScore none U t) = _
  rw [Finset.prod_eq_single (0:ZMod p)]
  · exact originalMarkedScore_marked none U 0 (Or.inl rfl)
  · intro t _ ht
    apply originalMarkedScore_unmarked
    rintro (h|⟨i,hi,_⟩)
    · exact ht h
    · contradiction
  · simp

private theorem double_observable [∀ i,NeZero (Box i)] (j : Fin p) (hj : 0<j.val) :
    wilsonPeriodicSlabObservable (N:=N) (L:=Box) (markedScoreWord (some j)) =
      fun U => ((originalSlabScore 0 U * originalSlabScore (ZMod.finEquiv p j) U : ℝ):ℂ) := by
  funext U
  let q := ZMod.finEquiv p j
  have hq : q≠0 := by
    intro h
    exact (ne_of_gt hj) ((finEquiv_zero_iff j).mp h)
  change (∏ t : ZMod p, originalMarkedScore (some j) U t) = _
  have hp : (∏ t ∈ ({0,q}:Finset (ZMod p)), originalMarkedScore (some j) U t) =
      ∏ t : ZMod p, originalMarkedScore (some j) U t := by
    apply Finset.prod_subset (by simp)
    intro t _ ht
    apply originalMarkedScore_unmarked
    rintro (h|⟨i,hi,h⟩)
    · exact ht (by simp [h])
    · injection hi with hi
      subst i
      exact ht (by simp [h,q])
  rw [← hp,Finset.prod_insert (by simpa only [Finset.mem_singleton] using Ne.symm hq),Finset.prod_singleton,
    originalMarkedScore_marked _ _ _ (Or.inl rfl),
    originalMarkedScore_marked _ _ _ (Or.inr ⟨j,rfl,rfl⟩),Complex.ofReal_mul]

private theorem markedScoreWord_trace [hBox : ∀ i,NeZero (Box i)] {b : ℝ} (hb : 0<b)
    (hp : 1<p) (j : Option (Fin p)) (hj : ∀ i,j=some i→i.val+1<p)
    {I : Type*} (e : HilbertBasis I ℂ H) :
    HasSum (fun i=>⟪e i,orderedWilsonSlabTransfer (S:=S) (N:=N) (r:=p) b (markedScoreWord j) (e i)⟫_ℂ /
      (partitionFunction N Box b:ℂ))
      (wilsonExpectationC N Box b (wilsonPeriodicSlabObservable (N:=N) (L:=Box) (markedScoreWord j))) := by
  exact @wilsonExpectationC_hasSum_orderedWilsonSlabTransfer N Box hBox b hb.le
    (markedScoreWord j) (markedScoreWord_gauge j) (markedScoreWord_close hp j hj) I e

private theorem integral_single_expectation [∀ i,NeZero (Box i)] (b : ℝ) :
    wilsonExpectationC N Box b (wilsonPeriodicSlabObservable (N:=N) (L:=Box) (markedScoreWord none)) =
      ((∫ U, originalSlabScore 0 U ∂wilsonMeasure N Box b : ℝ):ℂ) := by
  rw [single_observable,← integral_wilsonMeasure_complex,integral_complex_ofReal]

private theorem integral_double_expectation [∀ i,NeZero (Box i)] (b : ℝ) (j : Fin p) (hj : 0<j.val) :
    wilsonExpectationC N Box b
      (wilsonPeriodicSlabObservable (N:=N) (L:=Box) (markedScoreWord (some j))) =
      ((∫ U, originalSlabScore 0 U * originalSlabScore (ZMod.finEquiv p j) U
        ∂wilsonMeasure N Box b : ℝ):ℂ) := by
  rw [double_observable j hj,← integral_wilsonMeasure_complex]
  simp only [← Complex.ofReal_mul,integral_complex_ofReal]

private theorem score_mean_of_native_realization [∀ i,NeZero (Box i)] {b : ℝ} (hb : 0<b)
    (hp : 1<p) (T : ThermalTransfer H) (A : H→L[ℂ]H)
    (ht : T.op=spatialPhysicalWilsonTransfer b) (hz : T.Z p=partitionFunction N Box b)
    (ha : A=insertedWilsonSlabTransfer b slabScore) :
    T.mean p 1 A = ((∫ U, originalSlabScore 0 U ∂wilsonMeasure N Box b : ℝ):ℂ) := by
  have h := markedScoreWord_trace (N:=N) (S:=S) hb hp none (by simp) T.basis
  have hB : orderedWilsonSlabTransfer (S:=S) (N:=N) (r:=p) b (markedScoreWord none) =
      A*T.op^(p-1) :=
    (ordered_single hb hp).trans (congrArg₂ (·*·) ha.symm (congrArg (·^(p-1)) ht.symm))
  have hm := mean_eq_of_ordered_sum T hp A _ _ _ hB hz.symm h
  exact hm.trans (integral_single_expectation b)

/-- The mean insertion of the actual energy kernel equals the genuine
periodic Wilson expectation of the signed one-step action. -/
theorem originalSlabScore_mean_eq [∀ i,NeZero (Box i)] {b : ℝ} (hb : 0<b)
    (hp : 1<p) :
    let T := transfer N S hb.le
    let A := insertedWilsonSlabTransfer b slabScore
    T.mean p 1 A = ((∫ U, originalSlabScore 0 U ∂wilsonMeasure N Box b : ℝ):ℂ) :=
  score_mean_of_native_realization hb hp (transfer N S hb.le) (insertedWilsonSlabTransfer b slabScore)
    (op_eq N S hb.le) (Z_eq N S hb.le p) rfl

private theorem score_pair_of_native_realization [∀ i,NeZero (Box i)] {b : ℝ} (hb : 0<b)
    (j : Fin p) (hj : 0<j.val) (hj' : j.val+1<p)
    (T : ThermalTransfer H) (A : H→L[ℂ]H)
    (ht : T.op=spatialPhysicalWilsonTransfer b) (hz : T.Z p=partitionFunction N Box b)
    (ha : A=insertedWilsonSlabTransfer b slabScore) (hA : star A=A) :
    T.pair p 1 (j.val-1) A =
      ((∫ U, originalSlabScore 0 U * originalSlabScore (ZMod.finEquiv p j) U
        ∂wilsonMeasure N Box b : ℝ):ℂ) := by
  have hp : 1<p := by omega
  have h := markedScoreWord_trace (N:=N) (S:=S) hb hp (some j)
    (by intro i hi; injection hi with hi; subst i; exact hj') T.basis
  have hB : orderedWilsonSlabTransfer (S:=S) (N:=N) b (markedScoreWord (some j)) =
      (A*T.op^(j.val-1)*A)*T.op^(p-(j.val+1)) :=
    (ordered_double hb j hj).trans (congrArg₂ (·*·)
      (congrArg₂ (·*·) (congrArg₂ (·*·) ha.symm (congrArg (·^(j.val-1)) ht.symm)) ha.symm)
      (congrArg₂ (·^·) ht.symm (by omega : p-j.val-1=p-(j.val+1))))
  have hm := mean_eq_of_ordered_sum T hj' (A*T.op^(j.val-1)*A) _ _ _ hB hz.symm h
  exact (pair_eq_mean_width_one T p j.val hj A hA).trans (hm.trans (integral_double_expectation b j hj))

/-- The third and fourth factors are precisely the free periods between
the two width-one energy insertions. The self-adjoint energy operator
identifies this ordered trace with the native Lehmann pair. -/
theorem originalSlabScore_pair_eq [∀ i,NeZero (Box i)] {b : ℝ} (hb : 0<b)
    (j : Fin p) (hj : 0<j.val) (hj' : j.val+1<p) :
    let T := transfer N S hb.le
    let A := insertedWilsonSlabTransfer b slabScore
    T.pair p 1 (j.val-1) A =
      ((∫ U, originalSlabScore 0 U * originalSlabScore (ZMod.finEquiv p j) U
        ∂wilsonMeasure N Box b : ℝ):ℂ) :=
  score_pair_of_native_realization hb j hj hj' (transfer N S hb.le) (insertedWilsonSlabTransfer b slabScore)
    (op_eq N S hb.le) (Z_eq N S hb.le p) rfl (inserted_slabScore_selfAdjoint hb)

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
