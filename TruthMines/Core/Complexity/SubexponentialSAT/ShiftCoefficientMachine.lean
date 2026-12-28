module

public import TruthMines.Core.Complexity.SubexponentialSAT.CorrectionLoop
public import TruthMines.Core.Complexity.SubexponentialSAT.ExceptionalSum
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionSetup

/-! Compute any coefficient of the shifted incidence form using the
actual local, exceptional and correction scans. The degree-zero and
positive-degree cases are runtime branches of one bounded program. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ShiftCoefficientMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary
open scoped BigOperators Polynomial Classical

variable {S A : Type} [DecidableEq S] [DecidableEq A]

structure Roles (S A : Type) where
  base : LocalFormMachine.Roles S A
  degree : S
  rem : S
  acc : S
  one : S
  span : S
  copies : S
  support : A
  taylorMagnitudes : A
  taylorSigns : A
  exceptionMagnitudes : A
  exceptionSigns : A
  measurements : A

def Roles.correction (r : Roles S A) : CorrectionMachine.Roles S A :=
  ⟨r.base,r.degree,r.support,r.taylorMagnitudes,r.taylorSigns⟩
def Roles.exceptional (r : Roles S A) : ExceptionalMachine.Roles S A :=
  ⟨r.base.targetLabel,r.base.targetCopy,r.copies,r.base.modulus,r.exceptionMagnitudes,r.exceptionSigns,r.measurements⟩
def Roles.controls (r : Roles S A) : Fin 7→S :=
  ![r.base.addr.idx,r.rem,r.acc,r.one,r.span,r.copies,r.degree]

omit [DecidableEq S] [DecidableEq A] in
theorem Roles.ne (r : Roles S A) (h : Function.Injective r.controls) {i j : Fin 7} (hne : i≠j) :
    r.controls i≠r.controls j := fun he => hne (h he)

def setup (r : Roles S A) : List (S×Expr S A) :=
  [(r.base.addr.idx,.constant 0),(r.rem,.reg r.span),(r.acc,.constant 0)]

def coeff (r : Roles S A) (D E g R t : ℕ) : Stmt S A :=
  .seq (setMany (setup r)) (.ifNonzero r.degree
    (CorrectionMachine.loop r.correction D R t r.rem r.one r.acc)
    (.seq (LocalFormMachine.loop r.base D t r.rem r.one r.acc)
      (.set r.acc (modAdd r.base.modulus (.reg r.acc) (ExceptionalMachine.expr r.exceptional D E g)))))

def coeffCost (r : Roles S A) (D E g R t n : ℕ) : ℕ :=
  setManyCost (setup r)+1+
    max (((CorrectionMachine.term r.correction D R t).slots+14)*n+1)
      (((LocalFormMachine.term r.base D t).slots+14)*n+1+
        (modAdd r.base.modulus (.reg r.acc) (ExceptionalMachine.expr r.exceptional D E g)).slots+1)

theorem coeff_run {d k Q g b p : ℕ} [Fact p.Prime] (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (i : LiteralIndex G) (R j : ℕ) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d)))
    (h : LocalFormMachine.Data (p:=p) hd hg r.base G hw vs es hCounts t a x suffix i R (M.setScalar r.base.addr.idx w.val) B w)
    (hM : BoundedLanguage.Bounded B M) (hcontrols : Function.Injective r.controls)
    (hne : ∀ u∈LocalFormMachine.staticScalars r.base,u≠r.base.addr.idx ∧ u≠r.rem ∧ u≠r.acc)
    (hSpan : M.scalar r.span=(clauseBase (2*d))^k*(2*d)) (hCopies : M.scalar r.copies=b)
    (ho : M.scalar r.one=1) (hDegree : M.scalar r.degree=j)
    (H U : Finset (Fin d)) (hU : U⊆H) (y : Fin g→GroupMeasurements (Fin g) Q b R)
    (hSupport : M.array r.support=supportPairWord H U)
    (hMags : ArraySpec (fun j => (CoefficientTable.taylorValue (Q:=Q) hg R j).natAbs) (M.array r.taylorMagnitudes))
    (hSigns : ArraySpec (fun j => negativeBit (CoefficientTable.taylorValue (Q:=Q) hg R j)) (M.array r.taylorSigns))
    (hEMags : ArraySpec (fun j => (ExceptionalMachine.value (Q:=Q) hg R j).natAbs) (M.array r.exceptionMagnitudes))
    (hESigns : ArraySpec (fun j => negativeBit (ExceptionalMachine.value (Q:=Q) hg R j)) (M.array r.exceptionSigns))
    (hWord : ArraySpec (MeasurementTable.value R y) (M.array r.measurements))
    (hQ : Q≤B) (hB : 2*p≤B) (hPB : p*p≤B) (hD : (g*g)^Q≤B) (hgB : g≤B)
    (hT : ((Q*((g*g)^Q))*((g*g)^Q))*(2*R+1)≤B) (hR : 2*R+1≤B) :
    ∃ N u,u≤coeffCost r ((g*g)^Q) (exceptionalModes (Fin g) Q R).card g R t.val ((clauseBase (2*d))^k*(2*d)) ∧
      Run B (coeff r ((g*g)^Q) (exceptionalModes (Fin g) Q R).card g R t.val) M N u ∧
      BoundedLanguage.Bounded B N ∧ SumFrame r.base.addr.idx r.rem r.acc M N ∧
      N.scalar r.acc=((ringGroupedShift (S:=ZMod p) (familyIncidences G) (scanIncidenceLayout hd hg G hw vs es hCounts)
        R t U a x y i).coeff j).val := by
  let D := (g*g)^Q
  let E := (exceptionalModes (Fin g) Q R).card
  let n := (clauseBase (2*d))^k*(2*d)
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  let P := ((M.setScalar r.base.addr.idx 0).setScalar r.rem n).setScalar r.acc 0
  have hn : 0 < n := by dsimp [n]; unfold clauseBase; positivity
  let w0 : Fin n := ⟨0,hn⟩
  have hIR : r.base.addr.idx≠r.rem := r.ne hcontrols (by decide : (0:Fin 7)≠1)
  have hIA : r.base.addr.idx≠r.acc := r.ne hcontrols (by decide : (0:Fin 7)≠2)
  have hIO : r.base.addr.idx≠r.one := r.ne hcontrols (by decide : (0:Fin 7)≠3)
  have hRA : r.rem≠r.acc := r.ne hcontrols (by decide : (1:Fin 7)≠2)
  have hRO : r.rem≠r.one := r.ne hcontrols (by decide : (1:Fin 7)≠3)
  have hOA : r.one≠r.acc := r.ne hcontrols (by decide : (3:Fin 7)≠2)
  have hSP : r.span≠r.base.addr.idx := r.ne hcontrols (by decide : (4:Fin 7)≠0)
  have hSetupGood : setManyGood B (setup r) M := by
    change 0≤B ∧ (M.setScalar r.base.addr.idx 0).scalar r.span≤B ∧ 0≤B ∧ True
    rw [Registers.scalar_set_ne _ hSP]
    exact ⟨Nat.zero_le _,hM.scalar _,Nat.zero_le _,trivial⟩
  have hSetup : Run B (setMany (setup r)) M P (setManyCost (setup r)) := by
    simpa only [setup,setManyState,Expr.eval,Registers.scalar_set_ne _ hSP,hSpan,P] using
      setMany_run (setup r) M B hSetupGood
  have hP := hSetup.bounded hM
  have hFr : SumFrame r.base.addr.idx r.rem r.acc M P := ⟨by
    intro s hi hr ha
    simp [P,Registers.scalar_set_ne _ hi,Registers.scalar_set_ne _ hr,Registers.scalar_set_ne _ ha],rfl⟩
  have hFr' : SumFrame r.base.addr.idx r.rem r.acc (M.setScalar r.base.addr.idx w.val) P :=
    ⟨fun s hi hr ha => (hFr.scalar s hi hr ha).trans (Registers.scalar_set_ne M hi _).symm,hFr.array⟩
  have hPI : P.scalar r.base.addr.idx=0 := by simp [P,Registers.scalar_set_ne _ hIR,Registers.scalar_set_ne _ hIA]
  have hPR : P.scalar r.rem=n := by simp [P,Registers.scalar_set_ne _ hRA]
  have hPA : P.scalar r.acc=0 := by simp [P]
  have hPO : P.scalar r.one=1 := by rw [hFr.scalar _ hIO.symm hRO.symm hOA,ho]
  have hDeg : r.degree≠r.base.addr.idx ∧ r.degree≠r.rem ∧ r.degree≠r.acc :=
    ⟨r.ne hcontrols (by decide : (6:Fin 7)≠0),r.ne hcontrols (by decide : (6:Fin 7)≠1),
      r.ne hcontrols (by decide : (6:Fin 7)≠2)⟩
  have hPD := (hFr.scalar _ hDeg.1 hDeg.2.1 hDeg.2.2).trans hDegree
  have hData := h.transfer hd hg r.base G hw vs es hCounts t a x suffix i R (M.setScalar r.base.addr.idx w.val)
    P B w w0 r.rem r.acc hP hPI hFr' hne
  have hT' : (Q*D)*D≤B := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*R+1)).trans hT
  by_cases hj : j=0
  · rw [hj] at hPD ⊢
    obtain ⟨Z,u,hu,hZ,hZb,hZF,hAcc⟩ := LocalFormMachine.loop_run hd hg r.base G hw vs es hCounts t a x suffix i R P B
      w0 r.rem r.one r.acc hData hQ hB hT' hIR hIO hRO hIA hRA hOA hne hPI hPR hPO hPA
    have hFZ : SumFrame r.base.addr.idx r.rem r.acc M Z :=
      ⟨fun s hi hr ha => (hZF.scalar s hi hr ha).trans (hFr.scalar s hi hr ha),hZF.array.trans hFr.array⟩
    have hs (s : S) (hs : s∈LocalFormMachine.staticScalars r.base) : Z.scalar s=P.scalar s :=
      hZF.scalar _ (hne _ hs).1 (hne _ hs).2.1 (hne _ hs).2.2
    have hZL : Z.scalar r.base.targetLabel=(labelPack hg (L.label i)).val := (hs _ (by simp [LocalFormMachine.staticScalars])).trans hData.targetLabel
    have hZC : Z.scalar r.base.targetCopy=(L.copy i).val := (hs _ (by simp [LocalFormMachine.staticScalars])).trans hData.targetCopy
    have hZm : Z.scalar r.base.modulus=p := (hs _ (by simp [LocalFormMachine.staticScalars])).trans hData.prime
    have hZB : Z.scalar r.copies=b := (hFZ.scalar _ (r.ne hcontrols (by decide : (5:Fin 7)≠0))
      (r.ne hcontrols (by decide : (5:Fin 7)≠1)) (r.ne hcontrols (by decide : (5:Fin 7)≠2))).trans hCopies
    obtain ⟨hEG,hEV⟩ := ExceptionalMachine.expr_eval hg r.exceptional R (L.label i) (L.copy i) y Z B hZb hZL hZC hZB hZm
      (by simpa [Roles.exceptional,hFZ.array] using hWord)
      (by simpa [Roles.exceptional,hFZ.array] using hEMags) (by simpa [Roles.exceptional,hFZ.array] using hESigns) hB hPB hD hgB
    let A0 := ringLocalForm (S:=ZMod p) (familyIncidences G) L R t (extendGroup (fun v => vs v t) a x) i
    let A1 := ∑ m∈(exceptionalModes (Fin g) Q R).attach,(integerExceptionalCoefficient R (L.label i) m.val : ZMod p)*
      ∑ h : Fin g,((y h (L.copy i,m)).val : ZMod p)
    obtain ⟨hCG,hCV⟩ := modAdd_correct r.base.modulus (.reg r.acc) (ExceptionalMachine.expr r.exceptional D E g)
      A0 A1 Z B hZb hZm hB (hZb.scalar _) hEG hAcc hEV
    let C := (ringGroupedShift (S:=ZMod p) (familyIncidences G) L R t U a x y i).coeff 0
    have he : C=A0+A1 := ringGroupedShift_coeff_zero (familyIncidences G) L R t U a x y i
    have hCV' : (modAdd r.base.modulus (.reg r.acc) (ExceptionalMachine.expr r.exceptional D E g)).eval Z=C.val := by
      rw [he,hCV]
    let N := Z.setScalar r.acc C.val
    have hN : Run B (.set r.acc (modAdd r.base.modulus (.reg r.acc) (ExceptionalMachine.expr r.exceptional D E g))) Z N
        ((modAdd r.base.modulus (.reg r.acc) (ExceptionalMachine.expr r.exceptional D E g)).slots+1) := by
      simpa only [N,hCV'] using Run.set Z r.acc _ hCG
    refine ⟨N,_,?_,Run.seq hSetup (Run.ifFalse hPD (Run.seq hZ hN)),hN.bounded hZb,⟨?_,hFZ.array⟩,by simp [N,C,L]⟩
    · change setManyCost (setup r)+(1+(u+((modAdd r.base.modulus (.reg r.acc) (ExceptionalMachine.expr r.exceptional D E g)).slots+1)))≤
        coeffCost r D E g R t.val n
      have hmax := le_max_right (((CorrectionMachine.term r.correction D R t.val).slots+14)*n+1)
        (((LocalFormMachine.term r.base D t.val).slots+14)*n+1+
          (modAdd r.base.modulus (.reg r.acc) (ExceptionalMachine.expr r.exceptional D E g)).slots+1)
      change u≤((LocalFormMachine.term r.base D t.val).slots+14)*n+1 at hu
      unfold coeffCost
      omega
    · intro s hi hr ha
      rw [show N.scalar s=Z.scalar s from Registers.scalar_set_ne Z ha _]
      exact hFZ.scalar s hi hr ha
  · obtain ⟨h',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    obtain ⟨N,u,hu,hN,hNb,hNF,hAcc⟩ := CorrectionMachine.loop_run hd hg r.correction G hw vs es hCounts t a x suffix i R h'
      P B w0 r.rem r.one r.acc hData H U hU y (by simpa [Roles.correction,hFr.array] using hSupport) hPD
      (by simpa [Roles.correction,hFr.array] using hMags) (by simpa [Roles.correction,hFr.array] using hSigns)
      hQ hB hT hR hIR hIO hRO hIA hRA hOA hne hDeg hPI hPR hPO hPA
    refine ⟨N,_,?_,Run.seq hSetup (Run.ifTrue (by omega : 0<P.scalar r.degree) hN),hNb,
      ⟨fun s hi hr ha => (hNF.scalar s hi hr ha).trans (hFr.scalar s hi hr ha),hNF.array.trans hFr.array⟩,hAcc⟩
    change setManyCost (setup r)+(1+u)≤coeffCost r D E g R t.val n
    have hmax := le_max_left (((CorrectionMachine.term r.correction D R t.val).slots+14)*n+1)
      (((LocalFormMachine.term r.base D t.val).slots+14)*n+1+
        (modAdd r.base.modulus (.reg r.acc) (ExceptionalMachine.expr r.exceptional D E g)).slots+1)
    change u≤((CorrectionMachine.term r.correction D R t.val).slots+14)*n+1 at hu
    unfold coeffCost
    omega

end TruthMines.Core.Complexity.SubexponentialSAT.ShiftCoefficientMachine
