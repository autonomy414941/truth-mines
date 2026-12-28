module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleTables

/-! Test the two complete count tables by exact integer inequalities.
No approximate probability or numerical comparison is used. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary GroupLabel
open scoped Classical

def groupUpperExpr : Expr Scalar Buffer := .binary .mul (.constant 2) (.reg variableCount)
def acceptedExpr : Expr Scalar Buffer := .binary .mul (.reg incidenceBalanceFlag) (.reg (balanceRoles 3))

def scheduleTest (Q s : ℕ) : Stmt Scalar Buffer :=
  let g := 2^s
  .seq (.set balanceUpper (.reg copies)) (.seq (balanceCompute ((g*g)^Q) 1 incidenceCountTable)
    (.seq (.set incidenceBalanceFlag (.reg (balanceRoles 3))) (.seq (.set balanceUpper groupUpperExpr)
      (.seq (balanceCompute (Q*g) g groupCountTable) (.set scheduleFound acceptedExpr)))))

def scheduleTestCost (Q s : ℕ) : ℕ :=
  let g := 2^s
  2+balanceComputeCost ((g*g)^Q) 1+2+(groupUpperExpr.slots+1)+balanceComputeCost (Q*g) g+(acceptedExpr.slots+1)

theorem ScheduleTables.reframeArrays {d k Q g : ℕ} {hd : 0<d} {hg : 0<g} {G : ClauseFamily (Fin d×Bool)}
    {vs : Fin d→Fin Q→Fin g} {es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin g} {M N : Registers Scalar Buffer}
    (h : ScheduleTables hd hg G vs es M) (ha : N.array=M.array) : ScheduleTables hd hg G vs es N := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [ha] using h.vTable
  · simpa [ha] using h.eTable
  · simpa [ha] using h.label
  · simpa [ha] using h.incidenceCounts
  · simpa [ha] using h.rankLength
  · simpa [ha] using h.rankValue
  · simpa [ha] using h.groupRanks'
  · simpa [ha] using h.groupCounts

theorem ScheduleSource.setFound {d k Q s dv de b B : ℕ} {G : ClauseFamily (Fin d×Bool)}
    {M : Registers Scalar Buffer} (h : ScheduleSource (k:=k) G Q s dv de b B M) (v : ℕ) (hv : v≤B) :
    ScheduleSource (k:=k) G Q s dv de b B (M.setScalar scheduleFound v) := by
  refine ⟨⟨h.widths.bounded.setScalar _ _ hv,?_,?_,?_,?_,?_,?_,h.widths.vbound,h.widths.ebound,h.widths.vpow,h.widths.epow⟩,?_,?_,?_,?_,?_,h.family',h.active⟩
  · exact (Registers.scalar_set_ne _ (by decide : variableCount≠scheduleFound) _).trans h.widths.variables'
  · exact (Registers.scalar_set_ne _ (by decide : factorCount≠scheduleFound) _).trans h.widths.factors
  · exact (Registers.scalar_set_ne _ (by decide : vWidth≠scheduleFound) _).trans h.widths.vwidth
  · exact (Registers.scalar_set_ne _ (by decide : eWidth≠scheduleFound) _).trans h.widths.ewidth
  · exact (Registers.scalar_set_ne _ (by decide : seedVLen≠scheduleFound) _).trans h.widths.firstLength
  · exact (Registers.scalar_set_ne _ (by decide : seedTotalLen≠scheduleFound) _).trans h.widths.length
  · exact (Registers.scalar_set_ne _ (by decide : one≠scheduleFound) _).trans h.one'
  · exact (Registers.scalar_set_ne _ (by decide : literalCount≠scheduleFound) _).trans h.literals
  · exact (Registers.scalar_set_ne _ (by decide : slotCount≠scheduleFound) _).trans h.span
  · exact (Registers.scalar_set_ne _ (by decide : incidenceCount≠scheduleFound) _).trans h.count
  · exact (Registers.scalar_set_ne _ (by decide : copies≠scheduleFound) _).trans h.copies'

structure TestFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,prepStable x→x≠scheduleFound→N.scalar x=M.scalar x
  array : N.array=M.array

theorem scheduleTest_run {d k Q s dv de b B : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool))
    (vs : Fin d→Fin Q→Fin (2^s)) (es : Fin ((clauseBase (2*d))^k)→Fin Q→Fin (2^s))
    (M : Registers Scalar Buffer) (h : ScheduleSource (k:=k) G Q s dv de b B M) (hB : ScheduleBounds d k Q s B)
    (hT : ScheduleTables hd (show 0<2^s by positivity) G vs es M) :
    ∃ N u,u≤scheduleTestCost Q s ∧ Run B (scheduleTest Q s) M N u ∧
      ScheduleSource (k:=k) G Q s dv de b B N ∧ ScheduleTables hd (show 0<2^s by positivity) G vs es N ∧ TestFrame M N ∧
      N.scalar scheduleFound=(if scheduleGood hd (show 0<2^s by positivity) G vs es b then 1 else 0) := by
  let g := 2^s
  let D := (g*g)^Q
  let n := (clauseBase (2*d))^k*(2*d)
  let f := bucketPrefix (rectActive (k:=k) G) (rectLabel hd (show 0<g by dsimp [g]; positivity) vs es) n
  let j := bucketPrefix (fun _ : Fin (Q*d) => true) (groupCode hd vs) (Q*d)
  let goodI := ∀ a,f a≤b
  let goodG := ∀ a,j a*g≤2*d
  let V := M.setScalar balanceUpper b
  have hV : Run B (.set balanceUpper (.reg copies)) M V 2 := by
    simpa only [V,Expr.eval,h.copies',Expr.slots] using Run.set M balanceUpper (.reg copies) (h.widths.bounded.scalar _)
  have hVb := hV.bounded h.widths.bounded
  have hnB : n≤B := by dsimp only [n]; rw [← h.span]; exact h.widths.bounded.scalar _
  have hiCap (a : Fin D) : f a*1≤B := by
    simp only [Nat.mul_one]
    exact (bucketPrefix_le _ _ _ _).trans hnB
  have h1 : 1≤B := by have := hB.boundTwo; omega
  obtain ⟨W,t,ht,hW,hWb,hWF,hWI⟩ := balanceCompute_run (m:=1) (c:=b) incidenceCountTable f V hVb (by simp [V])
    hT.incidenceCounts hB.boundD h1 h1 hiCap
  have hWI' : W.scalar (balanceRoles 3)=(if goodI then 1 else 0) := by
    rw [hWI]
    simp only [Nat.mul_one,goodI]
  let X := W.setScalar incidenceBalanceFlag (if goodI then 1 else 0)
  have hX : Run B (.set incidenceBalanceFlag (.reg (balanceRoles 3))) W X 2 := by
    simpa only [X,Expr.eval,hWI',Expr.slots] using Run.set W incidenceBalanceFlag (.reg (balanceRoles 3)) (hWb.scalar _)
  have hXb := hX.bounded hWb
  have hXFrame : AuxFrame [] M X := ((AuxFrame.set _ (by decide : ¬prepStable balanceUpper)).trans (AuxFrame.ofBalance hWF)).trans
    (AuxFrame.set _ (by decide : ¬prepStable incidenceBalanceFlag))
  have hXD := h.reframeAux hXb hXFrame (by decide) (by decide)
  have hUpper : groupUpperExpr.eval X=2*d := by simp [groupUpperExpr,Expr.eval,Op.eval,hXD.widths.variables']
  have h2dB : 2*d≤B := hXD.literals ▸ hXb.scalar literalCount
  have hUG : groupUpperExpr.Good B X := ⟨hB.boundTwo,hXb.scalar _,by change groupUpperExpr.eval X≤B; rw [hUpper]; exact h2dB⟩
  let Y := X.setScalar balanceUpper (2*d)
  have hY : Run B (.set balanceUpper groupUpperExpr) X Y (groupUpperExpr.slots+1) := by
    simpa only [Y,hUpper] using Run.set X balanceUpper _ hUG
  have hYb := hY.bounded hXb
  have hYA : Y.array=M.array := hWF.array
  have hjCap (a : Fin (Q*g)) : j a*g≤B := (Nat.mul_le_mul_right _ (bucketPrefix_le _ _ _ _)).trans hB.boundProduct
  have hYG : ArraySpec j (Y.array groupCountTable) := by rw [hYA]; exact hT.groupCounts
  obtain ⟨Z,u,hu,hZ,hZb,hZF,hZG⟩ := balanceCompute_run (m:=g) (c:=2*d) groupCountTable j Y hYb (by simp [Y])
    hYG hB.boundGroup hB.boundG h1 hjCap
  have hZG' : Z.scalar (balanceRoles 3)=(if goodG then 1 else 0) := hZG
  have hZI : Z.scalar incidenceBalanceFlag=(if goodI then 1 else 0) := by
    rw [hZF.scalar _ (by decide)]
    simp [Y,X,Registers.scalar_set_ne _ (by decide : incidenceBalanceFlag≠balanceUpper)]
  have hFlagVal : acceptedExpr.eval Z=(if goodI ∧ goodG then 1 else 0) := by
    simp only [acceptedExpr,Expr.eval,Op.eval,hZI,hZG']
    by_cases hi : goodI <;> by_cases hj : goodG <;> simp [hi,hj]
  have hFlagB : acceptedExpr.eval Z≤B := by rw [hFlagVal]; split <;> omega
  have hFlagGood : acceptedExpr.Good B Z := ⟨hZb.scalar _,hZb.scalar _,hFlagB⟩
  let N := Z.setScalar scheduleFound (if goodI ∧ goodG then 1 else 0)
  have hN : Run B (.set scheduleFound acceptedExpr) Z N (acceptedExpr.slots+1) := by
    simpa only [N,hFlagVal] using Run.set Z scheduleFound _ hFlagGood
  have hZFrame : AuxFrame [] M Z := (hXFrame.trans (AuxFrame.set _ (by decide : ¬prepStable balanceUpper))).trans (AuxFrame.ofBalance hZF)
  have hZD := h.reframeAux hZb hZFrame (by decide) (by decide)
  have hNA : N.array=M.array := hZF.array.trans hYA
  have hNBound : (if goodI ∧ goodG then 1 else 0)≤B := hFlagVal ▸ hFlagB
  refine ⟨N,2+(t+(2+((groupUpperExpr.slots+1)+(u+(acceptedExpr.slots+1))))),?_,
    Run.seq hV (Run.seq hW (Run.seq hX (Run.seq hY (Run.seq hZ hN)))),hZD.setFound _ hNBound,
    hT.reframeArrays hNA,⟨fun x hx hne => (Registers.scalar_set_ne _ hne _).trans (hZFrame.scalar x hx),hNA⟩,?_⟩
  · unfold scheduleTestCost
    dsimp only [D,g] at ht hu ⊢
    omega
  · change (if goodI ∧ goodG then 1 else 0)=(if scheduleGood hd _ G vs es b then 1 else 0)
    by_cases hh : scheduleGood hd (show 0<2^s by positivity) G vs es b
    · have h' : goodI ∧ goodG := hh
      simp [h',hh]
    · have h' : ¬(goodI ∧ goodG) := hh
      simp [h',hh]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
