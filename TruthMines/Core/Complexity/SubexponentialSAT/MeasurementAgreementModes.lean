module

public import TruthMines.Core.Complexity.SubexponentialSAT.MeasurementAgreementLoop
public import TruthMines.Core.Complexity.SubexponentialSAT.FiniteUnroll

/-! Exact comparison of every measurement in a local assignment.
The exceptional modes, being fixed parameters, are unrolled once;
the input-dependent copies use the ordinary verified counted loop. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary LabelExpression GroupLabel
open scoped Classical

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def copySetup (r : AgreementRoles S A) : List (S×Expr S A) :=
  [(r.base.targetCopy,.constant 0),(r.copyRem,.reg r.copies)]

def modeStep (r : AgreementRoles S A) (D E t m : ℕ) : Stmt S A :=
  .seq (setMany (copySetup r)) (allCopies r D E t m)

def allModes (r : AgreementRoles S A) (D E t : ℕ) : Stmt S A :=
  unroll E (fun m => modeStep r D E t m.val)

def modeCost (r : AgreementRoles S A) (D E t m n b : ℕ) : ℕ :=
  setManyCost (copySetup r)+
    (setManyCost (scanSetup r D)+(((term r.base D t m).slots+14)*n+1)+(compareExpr r E m).slots+10)*b+1

theorem allModes_run {d k Q g b : ℕ} (hd : 0 < d) (hg : 0 < g) (hb : 0 < b) (r : AgreementRoles S A)
    (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (vs : Fin d→Fin Q→Fin g) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g)
    (hCounts : ∀ a,bucketPrefix (rectActive (k:=k) G) (rectLabel hd hg vs es) ((clauseBase (2*d))^k*(2*d)) a≤b)
    (t : Fin Q) (a : Fin g) (x : GroupVariables (fun v => vs v t) a→Bool) (suffix : Fin d→Bool)
    (R : ℕ) (M : Registers S A) (B : ℕ)
    (w : Fin ((clauseBase (2*d))^k*(2*d)))
    (h : Data hd hg r.base G vs es t a x suffix ⟨0,hb⟩ R (M.setScalar r.base.addr.idx w.val) B w)
    (hM : BoundedLanguage.Bounded B M) (hcontrols : Function.Injective r.controls)
    (hne : ∀ s∈r.fixed,s∉r.modified)
    (hQ : Q≤B) (hB : 2*(2*((g*g)^Q)+1)≤B)
    (hSpan : M.scalar r.span=(clauseBase (2*d))^k*(2*d))
    (hCopies : M.scalar r.copies=b) (ho : M.scalar r.one=1)
    (flag : Bool) (hf : M.scalar r.flag=flag.toNat)
    (y : Fin g→GroupMeasurements (Fin g) Q b R)
    (hWord : ArraySpec (MeasurementTable.value R y) (M.array r.candidates)) :
    ∃ N u,u≤(univ : Finset (Fin (exceptionalModes (Fin g) Q R).card)).sup
        (fun j => modeCost r ((g*g)^Q) (exceptionalModes (Fin g) Q R).card t.val j.val ((clauseBase (2*d))^k*(2*d)) b)*
        (exceptionalModes (Fin g) Q R).card+1 ∧
      Run B (allModes r ((g*g)^Q) (exceptionalModes (Fin g) Q R).card t.val) M N u ∧
      BoundedLanguage.Bounded B N ∧ AgreementFrame r M N ∧
      N.scalar r.flag=(flag && decide
        (groupMeasurements (scanIncidenceLayout hd hg G hw vs es hCounts) R t a x=y a)).toNat := by
  let D := (g*g)^Q
  let E := (exceptionalModes (Fin g) Q R).card
  let n := (clauseBase (2*d))^k*(2*d)
  let L := scanIncidenceLayout hd hg G hw vs es hCounts
  let test (j : Fin E) := ∀ c : Fin b,groupMeasurements L R t a x (c,(MeasurementTable.modeEquiv R).symm j)=
    y a (c,(MeasurementTable.modeEquiv R).symm j)
  let P (j : ℕ) (N : Registers S A) := AgreementFrame r M N ∧
    N.scalar r.flag=(flag && decide (∀ m : Fin E,m.val<j→test m)).toNat
  let cost := (univ : Finset (Fin E)).sup (fun j => modeCost r D E t.val j.val n b)
  have hbB : b≤B := hCopies ▸ hM.scalar r.copies
  have hwB : w.val≤B := h.addresses.idx ▸ h.addresses.bounded.scalar _
  have hStep (j : Fin E) (N : Registers S A) (hNb : BoundedLanguage.Bounded B N) (hP : P j.val N) :
      ∃ Z u,u≤cost ∧ Run B (modeStep r D E t.val j.val) N Z u ∧
        BoundedLanguage.Bounded B Z ∧ P (j.val+1) Z := by
    let m := (MeasurementTable.modeEquiv (Q:=Q) (g:=g) R).symm j
    let W := (N.setScalar r.base.targetCopy 0).setScalar r.copyRem b
    have hNcopies := (hP.1.scalar _ (hne _ (by simp [AgreementRoles.fixed]))).trans hCopies
    have hCne : r.copies≠r.base.targetCopy := r.ne hcontrols (by decide : (6:Fin 9)≠8)
    have hSetupGood : setManyGood B (copySetup r) N := by
      change 0≤B ∧ (N.setScalar r.base.targetCopy 0).scalar r.copies≤B ∧ True
      rw [Registers.scalar_set_ne _ hCne]
      exact ⟨Nat.zero_le _,hNb.scalar _,trivial⟩
    have hSet : Run B (setMany (copySetup r)) N W (setManyCost (copySetup r)) := by
      simpa only [copySetup,setManyState,Expr.eval,Registers.scalar_set_ne _ hCne,hNcopies,W] using
        setMany_run (copySetup r) N B hSetupGood
    have hW := hSet.bounded hNb
    have hWF : AgreementFrame r M W := ⟨by
      intro s hs
      have hTC : s≠r.base.targetCopy := fun he => hs (by simp [AgreementRoles.modified,he])
      have hCR : s≠r.copyRem := fun he => hs (by simp [AgreementRoles.modified,he])
      rw [show W.scalar s=N.scalar s from by simp [W,Registers.scalar_set_ne _ hTC,Registers.scalar_set_ne _ hCR]]
      exact hP.1.scalar _ hs,hP.1.array⟩
    let V := W.setScalar r.base.addr.idx w.val
    have hV := hW.setScalar r.base.addr.idx w.val hwB
    have hScalar (s : S) (hs : s∈r.fixed) : V.scalar s=(M.setScalar r.base.addr.idx w.val).scalar s := by
      have hN := hne s hs
      have hi : s≠r.base.addr.idx := fun hh => hN (by simp [AgreementRoles.modified,hh])
      rw [Registers.scalar_set_ne _ hi,Registers.scalar_set_ne _ hi]
      exact hWF.scalar _ hN
    have hArray : V.array=(M.setScalar r.base.addr.idx w.val).array := hWF.array
    have hWI : W.scalar r.base.targetCopy=0 := by
      have hh : r.base.targetCopy≠r.copyRem := r.ne hcontrols (by decide : (8:Fin 9)≠4)
      simp [W,Registers.scalar_set_ne _ hh]
    have hWR : W.scalar r.copyRem=b := by simp [W]
    have hDat : Data hd hg r.base G vs es t a x suffix ⟨0,hb⟩ R V B w := by
      refine ⟨⟨hV,?_,?_,by simp [V],?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa [hArray] using h.addresses.vTable
      · simpa [hArray] using h.addresses.eTable
      · exact (hScalar _ (by simp [AgreementRoles.fixed])).trans h.addresses.literals
      · exact (hScalar _ (by simp [AgreementRoles.fixed])).trans h.addresses.vcount
      · exact (hScalar _ (by simp [AgreementRoles.fixed])).trans h.addresses.fcount
      · rw [show V.scalar r.base.targetCopy=W.scalar r.base.targetCopy from Registers.scalar_set_ne _
          (r.ne hcontrols (by decide : (8:Fin 9)≠0)) _]
        exact hWI
      · exact (hScalar _ (by simp [AgreementRoles.fixed])).trans h.group
      · exact (hScalar _ (by simp [AgreementRoles.fixed])).trans h.modulus
      · simpa [hArray] using h.active
      · simpa [hArray] using h.label
      · simpa [hArray] using h.rankLength
      · simpa [hArray] using h.rankValue
      · simpa [hArray] using h.groupRanks
      · simpa [hArray] using h.digits
      · simpa [hArray] using h.magnitudes
      · simpa [hArray] using h.signs
    have hWF' : W.scalar r.flag=(flag && decide (∀ m : Fin E,m.val<j.val→test m)).toNat := by
      have hFC : r.flag≠r.base.targetCopy := r.ne hcontrols (by decide : (5:Fin 9)≠8)
      have hFR : r.flag≠r.copyRem := r.ne hcontrols (by decide : (5:Fin 9)≠4)
      have hPflag := hP.2
      change N.scalar r.flag=_ at hPflag
      simp only [W,Registers.scalar_set_ne _ hFC,Registers.scalar_set_ne _ hFR]
      exact hPflag
    obtain ⟨Z,u,hu,hZ,hZb,hZF,hFlag⟩ := allCopies_run hd hg hb r G hw vs es hCounts t a x suffix R m W B w
      hDat hW hcontrols hne hQ hB
      ((hWF.scalar _ (hne _ (by simp [AgreementRoles.fixed]))).trans hSpan)
      ((hWF.scalar _ (hne _ (by simp [AgreementRoles.fixed]))).trans hCopies)
      ((hWF.scalar _ (hne _ (by simp [AgreementRoles.fixed]))).trans ho)
      hWI hWR _ hWF' y (by simpa [hWF.array] using hWord)
    have hm : MeasurementTable.modeEquiv R m=j := Equiv.apply_symm_apply _ _
    have hZ' : Run B (allCopies r D E t.val j.val) W Z u := by simpa [hm] using hZ
    refine ⟨Z,setManyCost (copySetup r)+u,?_,Run.seq hSet hZ',hZb,⟨⟨?_,hZF.array.trans hWF.array⟩,?_⟩⟩
    · have hMC := Finset.le_sup (f:=fun j : Fin E => modeCost r D E t.val j.val n b) (mem_univ j)
      apply le_trans _ hMC
      dsimp only [modeCost]
      change u≤(setManyCost (scanSetup r D)+(((term r.base D t.val (MeasurementTable.modeEquiv R m).val).slots+14)*n+1)+
          (compareExpr r E (MeasurementTable.modeEquiv R m).val).slots+10)*b+1 at hu
      rw [hm] at hu
      omega
    · intro s hs
      exact (hZF.scalar s hs).trans (hWF.scalar s hs)
    · rw [hFlag]
      change ((flag && decide (∀ i : Fin E,i.val<j.val→test i)) && decide (test j)).toNat=
        (flag && decide (∀ i : Fin E,i.val<j.val+1→test i)).toNat
      have he : (∀ i : Fin E,i.val<j.val+1→test i)↔(∀ i : Fin E,i.val<j.val→test i) ∧ test j := by
        constructor
        · intro h
          exact ⟨fun i hi => h i (by omega),h j (by omega)⟩
        · rintro ⟨h,hj⟩ i hi
          by_cases he : i.val=j.val
          · have hi' : i=j := Fin.ext he
            simpa [hi'] using hj
          · exact h i (by omega)
      simp only [he]
      by_cases hA : ∀ i : Fin E,i.val<j.val→test i <;> by_cases hB : test j <;> simp [hB]
  obtain ⟨N,u,hu,hRun,hNb,hP⟩ := unroll_run E (fun j => modeStep r D E t.val j.val) B cost P hStep M hM
    ⟨⟨fun _ _ => rfl,rfl⟩,by simp [hf]⟩
  refine ⟨N,u,hu,hRun,hNb,hP.1,?_⟩
  rw [hP.2]
  have he : (∀ j : Fin E,j.val<E→test j)↔groupMeasurements L R t a x=y a := by
    constructor
    · intro h
      funext u
      exact h (MeasurementTable.modeEquiv R u.2) (MeasurementTable.modeEquiv R u.2).isLt u.1 |> fun h' => by simpa using h'
    · intro h j _ c
      exact congrFun h (c,(MeasurementTable.modeEquiv R).symm j)
  change (flag && decide (∀ j : Fin E,j.val<E→test j)).toNat=
    (flag && decide (groupMeasurements L R t a x=y a)).toNat
  simp only [he]

end TruthMines.Core.Complexity.SubexponentialSAT.MeasurementMachine
