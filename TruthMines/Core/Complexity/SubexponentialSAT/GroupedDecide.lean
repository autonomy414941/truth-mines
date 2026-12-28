module

public import TruthMines.Core.Complexity.SubexponentialSAT.FallbackSearch

/-! Complete native separated evaluator of a sufficiently large sparse
leaf. The selected seed is arbitrary among those satisfying the exact
integer balance conditions, and all such choices obey the same rate
bound. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression
open scoped Classical

def PrimeScanLaw (Q g R K c : ℕ) : Prop :=
  ∀ {d k b J B : ℕ} (C : Context d k Q g b) (M : Registers Scalar Buffer),
    RawLeafData C R J B M →
    Fintype.card (LiteralIndex C.G)≤K*d →
    M.scalar primeLimit=c*(d+1) →
    (c*(d+1)+1)^2≤B →
    0<J →
    Fintype.card (LiteralIndex C.G)*(2*R)<Q*J →
    ∃ N u,u≤primeScanCost C R (c*(d+1)) J ∧
      Run B (primeScan Q g R (exceptionalModes (Fin g) Q R).card (localScale (α:=Fin g) (Q:=Q) R)) M N u ∧
      RawLeafData C R J B N ∧ RawLeafFrame M N ∧
      N.scalar primeFound=(if countAssignments (familyIncidences C.G)=0 then 0 else 1)

theorem exists_primeScanLaw (Q g R K : ℕ) : ∃ c : ℕ,0<c ∧ Q≤c ∧ PrimeScanLaw Q g R K c :=
  exists_primeScan_decides_count Q g R K

theorem countAssignments_nonzero_iff {d : ℕ} (G : ClauseFamily (Fin d×Bool)) :
    countAssignments (familyIncidences G)≠0 ↔ ∃ x : Fin d→Bool,Covers G (trueLiterals x) := by
  unfold countAssignments
  rw [← Nat.pos_iff_ne_zero,Finset.card_pos]
  simp [Finset.Nonempty,familyIncidences_satisfied]

noncomputable def groupedDecide (Q s R c : ℕ) : Stmt Scalar Buffer :=
  .seq (groupedPrepare Q s R c) (primeScan Q (2^s) R (exceptionalModes (Fin (2^s)) Q R).card
    (localScale (α:=Fin (2^s)) (Q:=Q) R))

theorem groupedDecide_run {d k Q s R c B kv ke K : ℕ} (hd : 0<d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k)
    (hv : ∀ v,(univ.filter fun i : LiteralIndex G => (familyIncidences G).variableOf i=v).card≤kv)
    (he : ∀ e,(univ.filter fun i : LiteralIndex G => (familyIncidences G).clauseOf i=e).card≤ke)
    (hM : (kv+ke+1)*((2^s*2^s)^Q)^2≤Fintype.card (LiteralIndex G))
    (hN : (kv+ke+1)*Q*(2^s)^2≤d)
    (hInc : Fintype.card (LiteralIndex G)≤K*d)
    (M : Registers Scalar Buffer) (h : BitmapSource (k:=k) G B M)
    (hB : GroupedBounds d k Q s R c (Fintype.card (LiteralIndex G)) B)
    (hPrime : PrimeScanLaw Q (2^s) R K c) :
    let b := copyBudget Q (2^s) (Fintype.card (LiteralIndex G))
    let J := interpolationOrder Q R (Fintype.card (LiteralIndex G))
    ∃ N u dv de,∃ C : Context d k Q (2^s) b,
      u≤groupedPrepareCost Q s R c d k dv de+primeScanCost C R (c*(d+1)) J ∧
      Run B (groupedDecide Q s R c) M N u ∧ LeafSource (k:=k) G B N ∧
      2^dv≤2*(d+1) ∧ 2^de≤2*((clauseBase (2*d))^k+1) ∧ C.G=G ∧
      (∀ t : Fin Q,∀ a : Fin (2^s),Fintype.card (GroupVariables (fun v => C.L.varSchedule v t) a)*2^s≤2*d) ∧
      N.scalar primeFound=(if ∃ x : Fin d→Bool,Covers G (trueLiterals x) then 1 else 0) := by
  obtain ⟨V,t,dv,de,ht,hV,hDV,hDE,hVP,C,hCG,hRaw,hGroup⟩ := groupedPrepare_run hd G hw hv he hM hN M h hB
  have hCI : Fintype.card (LiteralIndex C.G)≤K*d := by rwa [hCG]
  have hCJ : 0 < interpolationOrder Q R (Fintype.card (LiteralIndex G)) := interpolationOrder_pos _ _ _
  have hCD : Fintype.card (LiteralIndex C.G)*(2*R)<Q*interpolationOrder Q R (Fintype.card (LiteralIndex G)) := by
    rw [hCG]
    exact interpolationOrder_degree hB.schedule.positiveQ
  obtain ⟨N,u,hu,hN,hND,_,hFound⟩ := hPrime C V hRaw hCI hVP hB.prime hCJ hCD
  have hLeaf : LeafSource (k:=k) G B N :=
    ⟨hND.bounded,hND.variables',hND.literals,hND.factors,hND.span,hND.one',by simpa only [hCG] using hND.family'⟩
  refine ⟨N,t+u,dv,de,C,by omega,Run.seq hV hN,hLeaf,hDV,hDE,hCG,hGroup,?_⟩
  rw [hFound,hCG]
  by_cases hx : ∃ x : Fin d→Bool,Covers G (trueLiterals x)
  · have hne := (countAssignments_nonzero_iff G).mpr hx
    simp [hx,hne]
  · have hz : countAssignments (familyIncidences G)=0 := by by_contra! hne; exact hx ((countAssignments_nonzero_iff G).mp hne)
    simp [hx,hz]

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
