module

public import TruthMines.Core.Complexity.SubexponentialSAT.TargetLoad
public import TruthMines.Core.Complexity.SubexponentialSAT.ShiftPolynomialMachine
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomialAffine
public import TruthMines.Core.Complexity.SubexponentialSAT.ClauseRectangular

/-! The actual unsatisfied-literal polynomial is computed from its
occupied slot, through the complete truncated shifted form and the
sign-dependent affine complement. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LiteralPolynomialMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression ModularPolynomial
open scoped Polynomial Classical

variable {S A : Type} [DecidableEq S] [DecidableEq A]

structure Roles (S A : Type) where
  shift : ShiftPolynomialMachine.Roles S A
  affine : Affine.Roles S
  slot : S
  length : S
  dst : A

def targets (r : Roles S A) : List S :=
  [r.shift.base.base.targetLabel,r.shift.base.base.targetCopy,r.shift.base.base.targetColor]
def affineModified (r : Roles S A) : List S := [r.affine.idx,r.affine.rem,r.affine.positive]
def changed (r : Roles S A) : List S := targets r++r.shift.modified++affineModified r

def prepared (r : Roles S A) (M : Registers S A) (label copy color : ℕ) : Registers S A :=
  ((M.setScalar r.shift.base.base.targetLabel label).setScalar r.shift.base.base.targetCopy copy).setScalar
    r.shift.base.base.targetColor color

def shiftSetup (r : Roles S A) : List (S×Expr S A) :=
  [(r.shift.base.degree,.constant 0),(r.shift.degreeRem,.reg r.length)]

def affineSetup (r : Roles S A) : List (S×Expr S A) :=
  [(r.affine.idx,.constant 0),(r.affine.rem,.reg r.length),(r.affine.positive,.binary .mod (.reg r.slot) (.constant 2))]

def compute (r : Roles S A) (D E g R t : ℕ) : Stmt S A :=
  .seq (TargetLoad.load r.shift.base.base r.slot t) (.seq (setMany (shiftSetup r))
    (.seq (ShiftPolynomialMachine.loop r.shift D E g R t)
      (.seq (setMany (affineSetup r)) (Affine.loop r.affine r.shift.dst r.dst))))

structure Frame (r : Roles S A) (M N : Registers S A) : Prop where
  scalar : ∀ s : S,s∉changed r→N.scalar s=M.scalar s
  array : ∀ a : A,a≠r.shift.dst→a≠r.dst→N.array a=M.array a

theorem compute_run {d k Q g b p : ℕ} [Fact p.Prime] (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (i : LiteralIndex G) (R J : ℕ) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d)))
    (hPrepared : LocalFormMachine.Data (p:=p) hd hg r.shift.base.base G hw vs es hCounts t a x suffix i R
      ((prepared r M (labelPack hg ((scanIncidenceLayout hd hg G hw vs es hCounts).label i)).val
        ((scanIncidenceLayout hd hg G hw vs es hCounts).copy i).val (es (factorCode G hw i.1) t).val).setScalar
        r.shift.base.base.addr.idx w.val) B w)
    (hAddr : LabelExpression.Data hd (TargetLoad.targetAddress r.shift.base.base r.slot) r.shift.base.base.vc r.shift.base.base.ec
      vs es M B (incidenceSlot (k:=k) hd G hw i).val)
    (hcontrols : Function.Injective r.shift.base.controls)
    (hne : ∀ u∈LocalFormMachine.staticScalars r.shift.base.base,u∉r.shift.modified)
    (hCtrl : ∀ j : Fin 7,r.shift.base.controls j≠r.shift.degreeRem)
    (hRead : ∀ a∈r.shift.readArrays,a≠r.shift.dst)
    (hTarget : Function.Injective (TargetLoad.controls r.shift.base.base r.slot))
    (hFixed : ∀ s∈[r.slot,r.length,r.shift.base.span,r.shift.base.copies,r.shift.base.one,r.affine.modulus,r.affine.scale,r.affine.one],
      s∉targets r ∧ s∉r.shift.modified)
    (hAffine : Function.Injective (![r.affine.idx,r.affine.rem,r.affine.positive,r.slot,r.length,r.affine.modulus,r.affine.scale,r.affine.one] : Fin 8→S))
    (hSpan : M.scalar r.shift.base.span=(clauseBase (2*d))^k*(2*d)) (hCopies : M.scalar r.shift.base.copies=b)
    (hOne : M.scalar r.shift.base.one=1) (hJ : M.scalar r.length=J)
    (hAffineOne : M.scalar r.affine.one=1) (hAffineP : M.scalar r.affine.modulus=p)
    (hScale : M.scalar r.affine.scale=((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p).val)
    (H U : Finset (Fin d)) (hU : U⊆H) (y : Fin g→GroupMeasurements (Fin g) Q b R)
    (hSupport : M.array r.shift.base.support=supportPairWord H U)
    (hMags : ArraySpec (fun j => (CoefficientTable.taylorValue (Q:=Q) hg R j).natAbs) (M.array r.shift.base.taylorMagnitudes))
    (hSigns : ArraySpec (fun j => negativeBit (CoefficientTable.taylorValue (Q:=Q) hg R j)) (M.array r.shift.base.taylorSigns))
    (hEMags : ArraySpec (fun j => (ExceptionalMachine.value (Q:=Q) hg R j).natAbs) (M.array r.shift.base.exceptionMagnitudes))
    (hESigns : ArraySpec (fun j => negativeBit (ExceptionalMachine.value (Q:=Q) hg R j)) (M.array r.shift.base.exceptionSigns))
    (hWord : ArraySpec (MeasurementTable.value R y) (M.array r.shift.base.measurements))
    (hQ : Q≤B) (hB : 2*p≤B) (hPB : p*p≤B) (hD : (g*g)^Q≤B) (hgB : g≤B)
    (hT : ((Q*((g*g)^Q))*((g*g)^Q))*(2*R+1)≤B) (hR : 2*R+1≤B)
    (hShiftLen : (M.array r.shift.dst).length=J) (hShiftRes : ∀ x∈M.array r.shift.dst,x<p)
    (hDstLen : (M.array r.dst).length=J) (hDst : r.shift.dst≠r.dst) :
    ∃ N u,u≤setManyCost (TargetLoad.setup r.shift.base.base r.slot t.val)+setManyCost (shiftSetup r)+
      (ShiftCoefficientMachine.coeffCost r.shift.base ((g*g)^Q) (exceptionalModes (Fin g) Q R).card g R t.val
        ((clauseBase (2*d))^k*(2*d))+12)*J+1+setManyCost (affineSetup r)+((Affine.expr r.affine r.shift.dst).slots+11)*J+1 ∧
      Run B (compute r ((g*g)^Q) (exceptionalModes (Fin g) Q R).card g R t.val) M N u ∧
      BoundedLanguage.Bounded B N ∧ Frame r M N ∧
      Coeffs J (ringGroupedShift (S:=ZMod p) (familyIncidences G) (scanIncidenceLayout hd hg G hw vs es hCounts) R t U a x y i)
        (N.array r.shift.dst) ∧
      Coeffs J (Affine.polynomial ((familyIncidences G).positive i) ((localScale (α:=Fin g) (Q:=Q) R : ℕ) : ZMod p)
        (ringGroupedShift (S:=ZMod p) (familyIncidences G) (scanIncidenceLayout hd hg G hw vs es hCounts) R t U a x y i)) (N.array r.dst) := by
  let D := (g*g)^Q
  let E := (exceptionalModes (Fin g) Q R).card
  let n := (clauseBase (2*d))^k*(2*d)
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  let F := ringGroupedShift (S:=ZMod p) (familyIncidences G) L R t U a x y i
  let s := (localScale (α:=Fin g) (Q:=Q) R : ZMod p)
  let base := r.shift.base.base
  let M0 := (prepared r M (labelPack hg (L.label i)).val (L.copy i).val (es (factorCode G hw i.1) t).val).setScalar base.addr.idx w.val
  have hm := hAddr.bounded
  have hJB : J≤B := hJ ▸ hm.scalar r.length
  have hwB : w.val≤B := hPrepared.addresses.idx ▸ hPrepared.addresses.bounded.scalar _
  have hneTarget {i j : Fin 6} (hne : i≠j) : TargetLoad.controls base r.slot i≠TargetLoad.controls base r.slot j :=
    fun he => hne (hTarget he)
  have hLC : base.targetLabel≠base.targetCopy := hneTarget (by decide : (1:Fin 6)≠2)
  have hLT : base.targetLabel≠base.targetColor := hneTarget (by decide : (1:Fin 6)≠3)
  have hCT : base.targetCopy≠base.targetColor := hneTarget (by decide : (2:Fin 6)≠3)
  obtain ⟨N,hN,hNb,hNA,hNS,hNL,hNC,hNT⟩ := TargetLoad.load_run hd hg base r.slot G hw vs es hCounts t i M B hAddr
    hPrepared.label hPrepared.rankLength hPrepared.rankValue hTarget hQ
  have hNfixed (q : S) (hq : q∈[r.slot,r.length,r.shift.base.span,r.shift.base.copies,r.shift.base.one,r.affine.modulus,r.affine.scale,r.affine.one]) :
      N.scalar q=M.scalar q := by
    have hh := (hFixed q hq).1
    simp only [targets,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
    exact hNS q hh.1 hh.2.1 hh.2.2
  have hNsrc (q : S) : N.scalar q=(prepared r M (labelPack hg (L.label i)).val (L.copy i).val (es (factorCode G hw i.1) t).val).scalar q := by
    change N.scalar q=(((M.setScalar base.targetLabel (labelPack hg (L.label i)).val).setScalar base.targetCopy
      (L.copy i).val).setScalar base.targetColor (es (factorCode G hw i.1) t).val).scalar q
    by_cases h1 : q=base.targetLabel
    · subst q
      simpa [L,Registers.scalar_set_ne _ hLC,Registers.scalar_set_ne _ hLT] using hNL
    · by_cases h2 : q=base.targetCopy
      · subst q
        simpa [L,Registers.scalar_set_ne _ hCT] using hNC
      · by_cases h3 : q=base.targetColor
        · subst q
          simpa using hNT
        · rw [show N.scalar q=M.scalar q from hNS _ h1 h2 h3]
          simp [Registers.scalar_set_ne _ h1,Registers.scalar_set_ne _ h2,Registers.scalar_set_ne _ h3]
  have hNLen : N.scalar r.length=J := (hNfixed _ (by simp)).trans hJ
  have hLenD : r.length≠r.shift.base.degree := fun h => (hFixed r.length (by simp)).2 (by simp [ShiftPolynomialMachine.Roles.modified,h])
  let P := (N.setScalar r.shift.base.degree 0).setScalar r.shift.degreeRem J
  have hSetGood : setManyGood B (shiftSetup r) N := by
    change 0≤B ∧ (N.setScalar r.shift.base.degree 0).scalar r.length≤B ∧ True
    rw [Registers.scalar_set_ne _ hLenD]
    exact ⟨Nat.zero_le _,hNb.scalar _,trivial⟩
  have hSet : Run B (setMany (shiftSetup r)) N P (setManyCost (shiftSetup r)) := by
    simpa only [shiftSetup,setManyState,Expr.eval,hLenD,Registers.scalar_set_ne _ hLenD,hNLen,P] using
      setMany_run (shiftSetup r) N B hSetGood
  have hP := hSet.bounded hNb
  have hPS (q : S) (hD : q≠r.shift.base.degree) (hR : q≠r.shift.degreeRem) : P.scalar q=N.scalar q := by
    simp [P,Registers.scalar_set_ne _ hD,Registers.scalar_set_ne _ hR]
  have hPF (q : S) (hq : q∈[r.slot,r.length,r.shift.base.span,r.shift.base.copies,r.shift.base.one,r.affine.modulus,r.affine.scale,r.affine.one]) :
      P.scalar q=M.scalar q := by
    have hh := (hFixed q hq).2
    simp only [ShiftPolynomialMachine.Roles.modified,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
    exact (hPS q hh.2.2.2.1 hh.2.2.2.2).trans (hNfixed q hq)
  let V := P.setScalar base.addr.idx w.val
  have hV := hP.setScalar base.addr.idx w.val hwB
  have hData : LocalFormMachine.Data (p:=p) hd hg base G hw vs es hCounts t a x suffix i R V B w := by
    apply hPrepared.reframe hd hg base G hw vs es hCounts t a x suffix i R M0 V B w w hV (by simp [V])
    · intro q hq
      have hh := hne q hq
      simp only [ShiftPolynomialMachine.Roles.modified,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
      rw [show V.scalar q=P.scalar q from Registers.scalar_set_ne _ hh.1 _]
      rw [hPS q hh.2.2.2.1 hh.2.2.2.2,show M0.scalar q=(prepared r M (labelPack hg (L.label i)).val
        (L.copy i).val (es (factorCode G hw i.1) t).val).scalar q from Registers.scalar_set_ne _ hh.1 _]
      exact hNsrc q
    · intro z _
      exact congrFun hNA z
  have hPdegree : P.scalar r.shift.base.degree=0 := by
    simp [P,Registers.scalar_set_ne _ (show r.shift.base.degree≠r.shift.degreeRem from hCtrl 6)]
  have hPRem : P.scalar r.shift.degreeRem=J := by simp [P]
  have hD0 : Prefix J 0 F (P.array r.shift.dst) := ⟨by simpa [P,hNA] using hShiftLen,
    by simpa [P,hNA] using hShiftRes,by intro j hj; omega⟩
  obtain ⟨W,u,hu,hW,hWb,hWF,hCoeff⟩ := ShiftPolynomialMachine.loop_run hd hg r.shift G hw vs es hCounts t a x suffix i R J P B w hData hP
    hcontrols hne hCtrl hRead ((hPF _ (by simp)).trans hSpan) ((hPF _ (by simp)).trans hCopies)
    ((hPF _ (by simp)).trans hOne) hPdegree hPRem H U hU y
    (by simpa [P,hNA] using hSupport) (by simpa [P,hNA] using hMags) (by simpa [P,hNA] using hSigns)
    (by simpa [P,hNA] using hEMags) (by simpa [P,hNA] using hESigns) (by simpa [P,hNA] using hWord)
    hQ hB hPB hD hgB hT hR hD0
  have hWfixed (q : S) (hq : q∈[r.slot,r.length,r.shift.base.span,r.shift.base.copies,r.shift.base.one,r.affine.modulus,r.affine.scale,r.affine.one]) :
      W.scalar q=M.scalar q := (hWF.scalar q (hFixed q hq).2).trans (hPF q hq)
  have hWSlot : W.scalar r.slot=(incidenceSlot (k:=k) hd G hw i).val.val := (hWfixed _ (by simp)).trans hAddr.idx
  have hWLen : W.scalar r.length=J := (hWfixed _ (by simp)).trans hJ
  have hneAff {i j : Fin 8} (hne : i≠j) :
      (![r.affine.idx,r.affine.rem,r.affine.positive,r.slot,r.length,r.affine.modulus,r.affine.scale,r.affine.one] : Fin 8→S) i≠
        (![r.affine.idx,r.affine.rem,r.affine.positive,r.slot,r.length,r.affine.modulus,r.affine.scale,r.affine.one] : Fin 8→S) j :=
    fun he => hne (hAffine he)
  have hLI : r.length≠r.affine.idx := hneAff (by decide : (4:Fin 8)≠0)
  have hSI : r.slot≠r.affine.idx := hneAff (by decide : (3:Fin 8)≠0)
  have hSR : r.slot≠r.affine.rem := hneAff (by decide : (3:Fin 8)≠1)
  have hSign : (W.scalar r.slot)%2=((familyIncidences G).positive i).toNat := by
    rw [hWSlot,rectSign_incidence hd G hw i]
  let AState := ((W.setScalar r.affine.idx 0).setScalar r.affine.rem J).setScalar r.affine.positive ((familyIncidences G).positive i).toNat
  have hTwo : 2≤B := by have := (Fact.out : p.Prime).pos; omega
  have hSetupA : setManyGood B (affineSetup r) W := by
    change 0≤B ∧ (W.setScalar r.affine.idx 0).scalar r.length≤B ∧
      (Expr.binary .mod (.reg r.slot) (.constant 2)).Good B ((W.setScalar r.affine.idx 0).setScalar r.affine.rem
      ((W.setScalar r.affine.idx 0).scalar r.length)) ∧ True
    rw [Registers.scalar_set_ne _ hLI,hWLen]
    refine ⟨Nat.zero_le _,hJB,⟨?_,hTwo,?_⟩,trivial⟩
    · change ((W.setScalar r.affine.idx 0).setScalar r.affine.rem J).scalar r.slot≤B
      rw [Registers.scalar_set_ne _ hSR,Registers.scalar_set_ne _ hSI]
      exact hWb.scalar _
    · change ((W.setScalar r.affine.idx 0).setScalar r.affine.rem J).scalar r.slot%2≤B
      rw [Registers.scalar_set_ne _ hSR,Registers.scalar_set_ne _ hSI]
      exact (Nat.mod_le _ _).trans (hWb.scalar _)
  have hSetA : Run B (setMany (affineSetup r)) W AState (setManyCost (affineSetup r)) := by
    simpa only [affineSetup,setManyState,Expr.eval,Op.eval,Registers.scalar_set_ne _ hLI,hWLen,
      Registers.scalar_set_ne _ hSI,Registers.scalar_set_ne _ hSR,hSign,AState] using
      setMany_run (affineSetup r) W B hSetupA
  have hX := hSetA.bounded hWb
  have hXS (q : S) (hI : q≠r.affine.idx) (hR : q≠r.affine.rem) (hP : q≠r.affine.positive) :
      AState.scalar q=W.scalar q := by simp [AState,Registers.scalar_set_ne _ hI,Registers.scalar_set_ne _ hR,Registers.scalar_set_ne _ hP]
  have hXI : AState.scalar r.affine.idx=0 := by
    simp [AState,Registers.scalar_set_ne _ (show r.affine.idx≠r.affine.rem from hneAff (by decide : (0:Fin 8)≠1)),
      Registers.scalar_set_ne _ (show r.affine.idx≠r.affine.positive from hneAff (by decide : (0:Fin 8)≠2))]
  have hXR : AState.scalar r.affine.rem=J := by
    simp [AState,Registers.scalar_set_ne _ (show r.affine.rem≠r.affine.positive from hneAff (by decide : (1:Fin 8)≠2))]
  have hXo : AState.scalar r.affine.one=1 := (hXS _
    (hneAff (by decide : (7:Fin 8)≠0)) (hneAff (by decide : (7:Fin 8)≠1)) (hneAff (by decide : (7:Fin 8)≠2))).trans
      ((hWfixed _ (by simp)).trans hAffineOne)
  have hXp : AState.scalar r.affine.modulus=p := (hXS _
    (hneAff (by decide : (5:Fin 8)≠0)) (hneAff (by decide : (5:Fin 8)≠1)) (hneAff (by decide : (5:Fin 8)≠2))).trans
      ((hWfixed _ (by simp)).trans hAffineP)
  have hXs : AState.scalar r.affine.scale=s.val := (hXS _
    (hneAff (by decide : (6:Fin 8)≠0)) (hneAff (by decide : (6:Fin 8)≠1)) (hneAff (by decide : (6:Fin 8)≠2))).trans
      ((hWfixed _ (by simp)).trans hScale)
  have hXPos : AState.scalar r.affine.positive=((familyIncidences G).positive i).toNat := by simp [AState]
  have hXLen : (AState.array r.dst).length=J := by
    change (W.array r.dst).length=J
    rw [hWF.array _ hDst.symm]
    simpa [P,hNA] using hDstLen
  obtain ⟨Y,v,hv,hY,hYb,hYF,hYC⟩ := Affine.loop_run r.affine r.shift.dst r.dst s F
    ((familyIncidences G).positive i) AState B hX hB hXI hXR hXo hXp hXs hXPos hCoeff hXLen hDst
    (hneAff (by decide : (0:Fin 8)≠1)) (hneAff (by decide : (0:Fin 8)≠7)) (hneAff (by decide : (1:Fin 8)≠7))
    ⟨hneAff (by decide : (5:Fin 8)≠0),hneAff (by decide : (5:Fin 8)≠1)⟩
    ⟨hneAff (by decide : (6:Fin 8)≠0),hneAff (by decide : (6:Fin 8)≠1)⟩
    ⟨hneAff (by decide : (2:Fin 8)≠0),hneAff (by decide : (2:Fin 8)≠1)⟩
  refine ⟨Y,_,?_,Run.seq hN (Run.seq hSet (Run.seq hW (Run.seq hSetA hY))),hYb,⟨?_,?_⟩,?_,hYC⟩
  · change setManyCost (TargetLoad.setup base r.slot t.val)+(setManyCost (shiftSetup r)+(u+(setManyCost (affineSetup r)+v)))≤
      setManyCost (TargetLoad.setup base r.slot t.val)+setManyCost (shiftSetup r)+
        (ShiftCoefficientMachine.coeffCost r.shift.base D E g R t.val n+12)*J+1+setManyCost (affineSetup r)+
        ((Affine.expr r.affine r.shift.dst).slots+11)*J+1
    change u≤(ShiftCoefficientMachine.coeffCost r.shift.base D E g R t.val n+12)*J+1 at hu
    omega
  · intro q hq
    have hA' : q∉affineModified r := fun ha => hq (by simp [changed,ha])
    simp only [affineModified,List.mem_cons,List.not_mem_nil,or_false,not_or] at hA'
    rw [hYF.scalar q hA'.1 hA'.2.1,hXS q hA'.1 hA'.2.1 hA'.2.2]
    have hShift : q∉r.shift.modified := fun hs => hq (by simp [changed,hs])
    rw [hWF.scalar q hShift]
    simp only [ShiftPolynomialMachine.Roles.modified,List.mem_cons,List.not_mem_nil,or_false,not_or] at hShift
    rw [hPS q hShift.2.2.2.1 hShift.2.2.2.2]
    have hT : q∉targets r := fun ht => hq (by simp [changed,ht])
    simp only [targets,List.mem_cons,List.not_mem_nil,or_false,not_or] at hT
    exact hNS q hT.1 hT.2.1 hT.2.2
  · intro a hs ht
    rw [hYF.array a ht]
    change W.array a=M.array a
    rw [hWF.array a hs]
    exact congrFun hNA a
  · rw [hYF.array r.shift.dst hDst]
    exact hCoeff

end TruthMines.Core.Complexity.SubexponentialSAT.LiteralPolynomialMachine
