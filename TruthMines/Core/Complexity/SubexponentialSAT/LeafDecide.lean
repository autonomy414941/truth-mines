module

public import TruthMines.Core.Complexity.SubexponentialSAT.ZeroLeaf

/-! End-to-end decision of each sparse leaf, with the correct runtime
dispatch to the all-seed separated evaluator or small-support fallback.
The zero-variable language is decided directly by its empty-clause bit. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary
open scoped Classical

def incidenceThreshold (k C Q s : ℕ) : ℕ := (2*C+k+1)*((2^s*2^s)^Q)^2
def variableThreshold (k C Q s : ℕ) : ℕ := (2*C+k+1)*Q*(2^s)^2
def fallbackBudget (k C Q s : ℕ) : ℕ := max (incidenceThreshold k C Q s) (variableThreshold k C Q s)

def largeLeafExpr (k C Q s : ℕ) : Expr Scalar Buffer :=
  .binary .mul (.binary .le (.constant (incidenceThreshold k C Q s)) (.reg incidenceCount))
    (.binary .le (.constant (variableThreshold k C Q s)) (.reg variableCount))

noncomputable def positiveLeaf (k C Q s R c : ℕ) : Stmt Scalar Buffer :=
  .seq (bitmapCompute k) (.seq (.set leafMode (largeLeafExpr k C Q s)) (.ifNonzero leafMode
    (.seq (groupedDecide Q s R c) (.set leafFound (.reg primeFound)))
    (.seq (fallbackSearch (fallbackBudget k C Q s)) (.set leafFound (.reg fallbackFound)))))

noncomputable def leafDecide (k C Q s R c : ℕ) : Stmt Scalar Buffer :=
  .ifNonzero variableCount (positiveLeaf k C Q s R c) (zeroLeaf k)

def leafOverhead (d k C Q s : ℕ) : ℕ :=
  bitmapComputeCost k ((clauseBase (2*d))^k*(2*d))+(largeLeafExpr k C Q s).slots+5

structure LeafBounds (d k C Q s R c m B : ℕ) : Prop where
  grouped : GroupedBounds d k Q s R c m B
  base : 2*d+2≤B
  small : fallbackBudget k C Q s≤B

inductive LeafCostCase {d k : ℕ} (G : ClauseFamily (Fin d×Bool)) (C Q s R c : ℕ) : ℕ→Prop
  | zero {u : ℕ} (hd : d=0) (hu : u≤(zeroLeafExpr k).slots+2) : LeafCostCase G C Q s R c u
  | fallback {u : ℕ} (hu : u≤leafOverhead d k C Q s+fallbackSearchCost d k (fallbackBudget k C Q s)) :
      LeafCostCase G C Q s R c u
  | grouped {u dv de : ℕ}
      (L : Context d k Q (2^s) (copyBudget Q (2^s) (Fintype.card (LiteralIndex G))))
      (hG : L.G=G) (hDV : 2^dv≤2*(d+1)) (hDE : 2^de≤2*((clauseBase (2*d))^k+1))
      (hM : incidenceThreshold k C Q s≤Fintype.card (LiteralIndex G))
      (hGroup : ∀ t : Fin Q,∀ a : Fin (2^s),Fintype.card (GroupVariables (fun v => L.L.varSchedule v t) a)*2^s≤2*d)
      (hu : u≤leafOverhead d k C Q s+groupedPrepareCost Q s R c d k dv de+
        primeScanCost L R (c*(d+1)) (interpolationOrder Q R (Fintype.card (LiteralIndex G)))) : LeafCostCase G C Q s R c u

theorem leafDecide_run {d k C Q s R c B : ℕ} (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    (hOcc : ∀ l : Fin d×Bool,(G.filter fun c => l∈c).card≤C)
    (M : Registers Scalar Buffer) (h : LeafSource (k:=k) G B M)
    (hB : LeafBounds d k C Q s R c (Fintype.card (LiteralIndex G)) B) (hPrime : PrimeScanLaw Q (2^s) R (2*C) c) :
    ∃ N u,Run B (leafDecide k C Q s R c) M N u ∧ LeafSource (k:=k) G B N ∧
      N.scalar leafFound=(if ∃ x : Fin d→Bool,Covers G (trueLiterals x) then 1 else 0) ∧ LeafCostCase (k:=k) G C Q s R c u := by
  by_cases hd0 : d=0
  · subst d
    obtain ⟨N,hN,hNb,hFound⟩ := zeroLeaf_decides G M h
    exact ⟨N,1+((zeroLeafExpr k).slots+1),Run.ifFalse h.variables' hN,hNb,hFound,LeafCostCase.zero rfl (by omega)⟩
  · have hd : 0<d := Nat.pos_of_ne_zero hd0
    have hTrue : 0<M.scalar variableCount := by rw [h.variables']; exact hd
    obtain ⟨V,t,ht,hV,hVD,hVF⟩ := bitmapSource_run hd hw M h hB.base
    let m := Fintype.card (LiteralIndex G)
    let I := incidenceThreshold k C Q s
    let D := variableThreshold k C Q s
    let large := I≤m ∧ D≤d
    have hI : I≤B := (le_max_left _ _).trans hB.small
    have hD : D≤B := (le_max_right _ _).trans hB.small
    have h1 : 1≤B := hVD.leaf.one' ▸ hVD.leaf.bounded.scalar one
    have hIG : (Expr.binary .le (.constant I) (.reg incidenceCount) : Expr Scalar Buffer).Good B V := by
      exact ⟨hI,hVD.leaf.bounded.scalar _,by change (if I≤V.scalar incidenceCount then 1 else 0)≤B; split <;> omega⟩
    have hDG : (Expr.binary .le (.constant D) (.reg variableCount) : Expr Scalar Buffer).Good B V := by
      exact ⟨hD,hVD.leaf.bounded.scalar _,by change (if D≤V.scalar variableCount then 1 else 0)≤B; split <;> omega⟩
    have hVal : (largeLeafExpr k C Q s).eval V=(if large then 1 else 0) := by
      change (if I≤V.scalar incidenceCount then 1 else 0)*(if D≤V.scalar variableCount then 1 else 0)=(if large then 1 else 0)
      rw [hVD.count,hVD.leaf.variables']
      change (if I≤m then 1 else 0)*(if D≤d then 1 else 0)=(if I≤m ∧ D≤d then 1 else 0)
      by_cases hI' : I≤m <;> by_cases hD' : D≤d <;> simp [hI',hD']
    have hValB : (largeLeafExpr k C Q s).eval V≤B := by rw [hVal]; split <;> omega
    have hG : (largeLeafExpr k C Q s).Good B V := ⟨hIG,hDG,hValB⟩
    let W := V.setScalar leafMode ((largeLeafExpr k C Q s).eval V)
    have hW : Run B (.set leafMode (largeLeafExpr k C Q s)) V W ((largeLeafExpr k C Q s).slots+1) := Run.set _ _ _ hG
    have hWD := hVD.setControl ((largeLeafExpr k C Q s).eval V) hValB (by decide) (by decide : incidenceCount≠leafMode)
    have hWM : W.scalar leafMode=(if large then 1 else 0) := by simp [W,hVal]
    by_cases hLarge : large
    · have hRun : 0<W.scalar leafMode := by simp [hWM,hLarge]
      have hM := hLarge.1
      have hD := hLarge.2
      have hv := familyIncidences_variable_card G C hOcc
      have he (e : ClauseIndex G) : (univ.filter fun i : LiteralIndex G => (familyIncidences G).clauseOf i=e).card≤k :=
        (familyIncidences_factor_card G e).trans_le (hw _ e.prop)
      have hInc : Fintype.card (LiteralIndex G)≤2*C*d := by simpa using familyIncidences_card G C hOcc
      obtain ⟨X,u,dv,de,L,hu,hX,hXb,hDV,hDE,hCG,hGroup,hFound⟩ := groupedDecide_run hd G hw hv he hM hD hInc W hWD hB.grouped hPrime
      let N := X.setScalar leafFound (X.scalar primeFound)
      have hN : Run B (.set leafFound (.reg primeFound)) X N 2 := Run.set _ _ _ (hXb.bounded.scalar _)
      refine ⟨N,1+(t+((largeLeafExpr k C Q s).slots+1+(1+(u+2)))),Run.ifTrue hTrue
        (Run.seq hV (Run.seq hW (Run.ifTrue hRun (Run.seq hX hN)))),hXb.reframe (hN.bounded hXb.bounded) (LeafFrame.set _ (by decide)),
        by simp [N,hFound],LeafCostCase.grouped L hCG hDV hDE hM hGroup ?_⟩
      unfold leafOverhead
      omega
    · have hRun : W.scalar leafMode=0 := by simp [hWM,hLarge]
      have hVars : (familyVars G).card≤fallbackBudget k C Q s := by
        have hSmall : m<I ∨ d<D := by dsimp only [large] at hLarge; omega
        rcases hSmall with hm|hd
        · exact (familyVars_card_le_incidence G).trans (hm.le.trans (le_max_left _ _))
        · have hc : (familyVars G).card≤d := by simpa only [Fintype.card_fin] using card_le_univ (familyVars G)
          exact hc.trans (hd.le.trans (le_max_right I D))
      obtain ⟨X,u,hu,hX,hXD,hFound⟩ := fallbackSearch_run hd G hw W hWD hB.grouped.schedule.boundTwo hB.small hVars
      let N := X.setScalar leafFound (X.scalar fallbackFound)
      have hN : Run B (.set leafFound (.reg fallbackFound)) X N 2 := Run.set _ _ _ (hXD.leaf.bounded.scalar _)
      refine ⟨N,1+(t+((largeLeafExpr k C Q s).slots+1+(1+(u+2)))),Run.ifTrue hTrue
        (Run.seq hV (Run.seq hW (Run.ifFalse hRun (Run.seq hX hN)))),hXD.leaf.reframe (hN.bounded hXD.leaf.bounded) (LeafFrame.set _ (by decide)),
        by simp [N,hFound],LeafCostCase.fallback ?_⟩
      unfold leafOverhead
      omega

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
