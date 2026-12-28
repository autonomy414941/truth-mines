module

public import TruthMines.Core.Complexity.SubexponentialSAT.ShiftCoefficientMachine
public import TruthMines.Core.Complexity.SubexponentialSAT.LocalFormReframe
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial

/-! The entire truncated shifted incidence form is computed by a
counted loop over its coefficients. All previously written
coefficients and every input table are preserved. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ShiftPolynomialMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial
open scoped BigOperators Polynomial Classical

variable {S A : Type} [DecidableEq S] [DecidableEq A]

structure Roles (S A : Type) where
  base : ShiftCoefficientMachine.Roles S A
  degreeRem : S
  dst : A

def Roles.modified (r : Roles S A) : List S :=
  [r.base.base.addr.idx,r.base.rem,r.base.acc,r.base.degree,r.degreeRem]

def Roles.readArrays (r : Roles S A) : List A :=
  LocalFormMachine.staticArrays r.base.base++
  [r.base.support,r.base.taylorMagnitudes,r.base.taylorSigns,r.base.exceptionMagnitudes,r.base.exceptionSigns,r.base.measurements]

structure Frame (r : Roles S A) (M N : Registers S A) : Prop where
  scalar : ∀ s : S,s∉r.modified→N.scalar s=M.scalar s
  array : ∀ a : A,a≠r.dst→N.array a=M.array a

def step (r : Roles S A) (D E g R t : ℕ) : Stmt S A :=
  .seq (ShiftCoefficientMachine.coeff r.base D E g R t) (.put r.dst (.reg r.base.degree) (.reg r.base.acc))

def loop (r : Roles S A) (D E g R t : ℕ) : Stmt S A :=
  forRange r.base.degree r.degreeRem r.base.one (step r D E g R t)

theorem loop_run {d k Q g b p : ℕ} [Fact p.Prime] (hd : 0 < d) (hg : 0 < g) (r : Roles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (i : LiteralIndex G) (R J : ℕ) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d)))
    (h : LocalFormMachine.Data (p:=p) hd hg r.base.base G hw vs es hCounts t a x suffix i R (M.setScalar r.base.base.addr.idx w.val) B w)
    (hM : BoundedLanguage.Bounded B M) (hcontrols : Function.Injective r.base.controls)
    (hne : ∀ u∈LocalFormMachine.staticScalars r.base.base,u∉r.modified)
    (hCtrl : ∀ j : Fin 7,r.base.controls j≠r.degreeRem)
    (hRead : ∀ a∈r.readArrays,a≠r.dst)
    (hSpan : M.scalar r.base.span=(clauseBase (2*d))^k*(2*d)) (hCopies : M.scalar r.base.copies=b)
    (ho : M.scalar r.base.one=1) (hDegree : M.scalar r.base.degree=0) (hRem : M.scalar r.degreeRem=J)
    (H U : Finset (Fin d)) (hU : U⊆H) (y : Fin g→GroupMeasurements (Fin g) Q b R)
    (hSupport : M.array r.base.support=supportPairWord H U)
    (hMags : ArraySpec (fun j => (CoefficientTable.taylorValue (Q:=Q) hg R j).natAbs) (M.array r.base.taylorMagnitudes))
    (hSigns : ArraySpec (fun j => negativeBit (CoefficientTable.taylorValue (Q:=Q) hg R j)) (M.array r.base.taylorSigns))
    (hEMags : ArraySpec (fun j => (ExceptionalMachine.value (Q:=Q) hg R j).natAbs) (M.array r.base.exceptionMagnitudes))
    (hESigns : ArraySpec (fun j => negativeBit (ExceptionalMachine.value (Q:=Q) hg R j)) (M.array r.base.exceptionSigns))
    (hWord : ArraySpec (MeasurementTable.value R y) (M.array r.base.measurements))
    (hQ : Q≤B) (hB : 2*p≤B) (hPB : p*p≤B) (hD : (g*g)^Q≤B) (hgB : g≤B)
    (hT : ((Q*((g*g)^Q))*((g*g)^Q))*(2*R+1)≤B) (hR : 2*R+1≤B)
    (hDest : Prefix J 0
      (ringGroupedShift (S:=ZMod p) (familyIncidences G) (scanIncidenceLayout hd hg G hw vs es hCounts) R t U a x y i)
        (M.array r.dst)) :
    ∃ N u,u≤(ShiftCoefficientMachine.coeffCost r.base ((g*g)^Q) (exceptionalModes (Fin g) Q R).card g R t.val
        ((clauseBase (2*d))^k*(2*d))+12)*J+1 ∧
      Run B (loop r ((g*g)^Q) (exceptionalModes (Fin g) Q R).card g R t.val) M N u ∧
      BoundedLanguage.Bounded B N ∧ Frame r M N ∧
      Coeffs J (ringGroupedShift (S:=ZMod p) (familyIncidences G) (scanIncidenceLayout hd hg G hw vs es hCounts) R t U a x y i)
        (N.array r.dst) := by
  let D := (g*g)^Q
  let E := (exceptionalModes (Fin g) Q R).card
  let n := (clauseBase (2*d))^k*(2*d)
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  let F := ringGroupedShift (S:=ZMod p) (familyIncidences G) L R t U a x y i
  let cost := ShiftCoefficientMachine.coeffCost r.base D E g R t.val n+3
  let P (j : ℕ) (N : Registers S A) := Frame r M N ∧ Prefix J j F (N.array r.dst)
  have hwB : w.val≤B := h.addresses.idx ▸ h.addresses.bounded.scalar _
  have hJB : J≤B := hRem ▸ hM.scalar r.degreeRem
  have hDO : r.base.degree≠r.base.one := r.base.ne hcontrols (by decide : (6:Fin 7)≠3)
  have hDR : r.base.degree≠r.degreeRem := hCtrl 6
  have hRO : r.degreeRem≠r.base.one := (hCtrl 3).symm
  have hne' (s : S) (hs : s∈LocalFormMachine.staticScalars r.base.base) :
      s≠r.base.base.addr.idx ∧ s≠r.base.rem ∧ s≠r.base.acc := by
    have hh := hne s hs
    simp only [Roles.modified,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  have hbody : ∀ j<J,∀ N : Registers S A,N.scalar r.base.degree=j→N.scalar r.degreeRem=J-j→N.scalar r.base.one=1→
      BoundedLanguage.Bounded B N→P j N→
      ∃ Z u,u≤cost ∧ Run B (step r D E g R t.val) N Z u ∧
        Z.scalar r.base.degree=j ∧ Z.scalar r.degreeRem=J-j ∧ Z.scalar r.base.one=1 ∧
        P (j+1) ((Z.setScalar r.base.degree (j+1)).setScalar r.degreeRem (J-(j+1))) := by
    intro j hj N hj' hr hn hNb hNP
    let V := N.setScalar r.base.base.addr.idx w.val
    have hV := hNb.setScalar r.base.base.addr.idx w.val hwB
    have hScalar (s : S) (hs : s∈LocalFormMachine.staticScalars r.base.base) :
        V.scalar s=(M.setScalar r.base.base.addr.idx w.val).scalar s := by
      rw [Registers.scalar_set_ne _ (hne' s hs).1,Registers.scalar_set_ne _ (hne' s hs).1]
      exact hNP.1.scalar _ (hne s hs)
    have hArray (z : A) (hz : z∈r.readArrays) : N.array z=M.array z :=
      hNP.1.array z (hRead z hz)
    have hDat := h.reframe hd hg r.base.base G hw vs es hCounts t a x suffix i R
      (M.setScalar r.base.base.addr.idx w.val) V B w w hV (by simp [V]) hScalar
      (fun z hz => hArray z (List.mem_append.mpr (Or.inl hz)))
    have hSpan' : N.scalar r.base.span=n := (hNP.1.scalar _ (by
      simp only [Roles.modified,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨r.base.ne hcontrols (by decide : (4:Fin 7)≠0),r.base.ne hcontrols (by decide : (4:Fin 7)≠1),
        r.base.ne hcontrols (by decide : (4:Fin 7)≠2),r.base.ne hcontrols (by decide : (4:Fin 7)≠6),hCtrl 4⟩)).trans hSpan
    have hCopies' : N.scalar r.base.copies=b := (hNP.1.scalar _ (by
      simp only [Roles.modified,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨r.base.ne hcontrols (by decide : (5:Fin 7)≠0),r.base.ne hcontrols (by decide : (5:Fin 7)≠1),
        r.base.ne hcontrols (by decide : (5:Fin 7)≠2),r.base.ne hcontrols (by decide : (5:Fin 7)≠6),hCtrl 5⟩)).trans hCopies
    obtain ⟨W,u,hu,hW,hWb,hWF,hAcc⟩ := ShiftCoefficientMachine.coeff_run hd hg r.base G hw vs es hCounts t a x suffix i R j N B w hDat
      hNb hcontrols hne' hSpan' hCopies' hn hj' H U hU y
      (by simpa [hArray r.base.support (by simp [Roles.readArrays])] using hSupport)
      (by simpa [hArray r.base.taylorMagnitudes (by simp [Roles.readArrays])] using hMags)
      (by simpa [hArray r.base.taylorSigns (by simp [Roles.readArrays])] using hSigns)
      (by simpa [hArray r.base.exceptionMagnitudes (by simp [Roles.readArrays])] using hEMags)
      (by simpa [hArray r.base.exceptionSigns (by simp [Roles.readArrays])] using hESigns)
      (by simpa [hArray r.base.measurements (by simp [Roles.readArrays])] using hWord)
      hQ hB hPB hD hgB hT hR
    have hWj : W.scalar r.base.degree=j := (hWF.scalar _
      (r.base.ne hcontrols (by decide : (6:Fin 7)≠0))
      (r.base.ne hcontrols (by decide : (6:Fin 7)≠1))
      (r.base.ne hcontrols (by decide : (6:Fin 7)≠2))).trans hj'
    have hWr : W.scalar r.degreeRem=J-j := (hWF.scalar _ (hCtrl 0).symm (hCtrl 1).symm (hCtrl 2).symm).trans hr
    have hWo : W.scalar r.base.one=1 := (hWF.scalar _
      (r.base.ne hcontrols (by decide : (3:Fin 7)≠0))
      (r.base.ne hcontrols (by decide : (3:Fin 7)≠1))
      (r.base.ne hcontrols (by decide : (3:Fin 7)≠2))).trans hn
    let Z := W.setArray r.dst ((N.array r.dst).set j (F.coeff j).val)
    have hLen : W.scalar r.base.degree < (W.array r.dst).length := by
      rw [hWj,hWF.array,hNP.2.length]; exact hj
    have hAcc' : W.scalar r.base.acc=(F.coeff j).val := hAcc
    have hZ : Run B (.put r.dst (.reg r.base.degree) (.reg r.base.acc)) W Z 3 := by
      simpa only [Z,Expr.eval,Expr.slots,hWj,hAcc',hWF.array] using
        Run.put W r.dst (.reg r.base.degree) (.reg r.base.acc) (hWb.scalar _) (hWb.scalar _) hLen
    have hZb := hZ.bounded hWb
    refine ⟨Z,u+3,by exact Nat.add_le_add_right hu _,Run.seq hW hZ,hWj,hWr,hWo,⟨⟨?_,?_⟩,?_⟩⟩
    · intro s hs
      have hh := hs
      simp only [Roles.modified,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
      rw [Registers.scalar_set_ne _ hh.2.2.2.2,Registers.scalar_set_ne _ hh.2.2.2.1]
      exact (hWF.scalar _ hh.1 hh.2.1 hh.2.2.1).trans (hNP.1.scalar s hs)
    · intro z hz
      change Z.array z=M.array z
      rw [show Z.array z=W.array z from Registers.array_set_ne W hz _,hWF.array]
      exact hNP.1.array z hz
    · change Prefix J (j+1) F (Z.array r.dst)
      rw [show Z.array r.dst=(N.array r.dst).set j (F.coeff j).val from Registers.array_set_same _ _ _]
      exact hNP.2.extend hj
  obtain ⟨N,u,hu,hN,_,_,_,hP⟩ := forRange_run r.base.degree r.degreeRem r.base.one hDR hDO hRO
    (step r D E g R t.val) B J cost hJB P hbody M 0 (by omega) hDegree (by simpa) ho hM
    ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,hDest⟩
  refine ⟨N,u,?_,hN,hN.bounded hM,hP.1,hP.2⟩
  simpa [cost,Nat.add_assoc] using hu

end TruthMines.Core.Complexity.SubexponentialSAT.ShiftPolynomialMachine
