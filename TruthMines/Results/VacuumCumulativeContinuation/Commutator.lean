module

public import TruthMines.Results.VacuumCumulativeContinuation.Twist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Commuting the vacuum curl equations in all four directions -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.Results.VacuumCumulativeContinuation.Polar

def alternate (U V : J → Pair) : Idx → Idx → Pair :=
  ![![0,U 0,U 1,U 2],![-U 0,0,V 2,-V 1],
    ![-U 1,-V 2,0,V 0],![-U 2,V 1,-V 0,0]]

private theorem alternate_eq {X : Idx → Idx → Pair} (ha : ∀ a b, X a b = -X b a)
    {U V : J → Pair} (ht : ∀ i, X 0 i.succ = U i)
    (hs : ∀ i, X (i+1).succ (i+2).succ = V i) :
    X = alternate U V := by
  have z (a) : X a a = 0 := by
    have h := ha a a
    apply Prod.ext <;> funext i j
    · have ht' := congrArg (fun x : Pair => x.1 i j) h
      change (X a a).1 i j = -(X a a).1 i j at ht'
      change (X a a).1 i j = 0
      linarith only [ht']
    have ht' := congrArg (fun x : Pair => x.2 i j) h
    change (X a a).2 i j = -(X a a).2 i j at ht'
    change (X a a).2 i j = 0
    linarith only [ht']
  funext a b
  fin_cases a <;> fin_cases b <;>
    first
    | exact z _
    | exact ht 0
    | exact ht 1
    | exact ht 2
    | exact hs 0
    | exact hs 1
    | exact hs 2
    | exact (ha _ _).trans (congrArg Neg.neg (ht 0))
    | exact (ha _ _).trans (congrArg Neg.neg (ht 1))
    | exact (ha _ _).trans (congrArg Neg.neg (ht 2))
    | exact (ha _ _).trans (congrArg Neg.neg (hs 0))
    | exact (ha _ _).trans (congrArg Neg.neg (hs 1))
    | exact (ha _ _).trans (congrArg Neg.neg (hs 2))

def symmetric (M : A3) := M 0 1 = M 1 0 ∧ M 0 2 = M 2 0 ∧ M 1 2 = M 2 1

private theorem square_symmetric (E B : STF) :
    symmetric (squared (blocks E B)).1 ∧ symmetric (squared (blocks E B)).2 := by
  norm_num [symmetric,squared,blocks,product,STF.val,Fin.sum_univ_three]
  repeat' first | constructor | ring

private theorem alternating_source (M : Pair) (he : symmetric M.1) (hb : symmetric M.2) (d : Idx) :
    source (fun a => alternate (fun l => exchange (twisted M l)) (twisted M) a d) =
    drive (deviate M.1,deviate M.2) d := by
  rcases he with ⟨e1,e2,e3⟩
  rcases hb with ⟨b1,b2,b3⟩
  induction d using Fin.cases
  · rw [drive,Fin.cases_zero]
    apply Prod.ext <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [source,curl,alternate,exchange,twisted,twist,turn,deviate,
        Fin.sum_univ_three,e1,e2,e3,b1,b2,b3] <;> ring
  · rename_i d
    rw [drive,Fin.cases_succ]
    apply Prod.ext <;> funext i j <;> fin_cases d <;> fin_cases i <;> fin_cases j <;>
      norm_num [source,curl,alternate,exchange,twisted,twist,turn,deviate,
        Fin.sum_univ_three,e1,e2,e3,b1,b2,b3] <;> ring

theorem commutator_source (E B : STF) (d : Idx) :
    let W := expand (pair E B)
    source (fun a => readPair (replace (bend W a d) W)) = drive (square (blocks E B)) d := by
  intro W
  let X : Idx → Idx → Pair := fun a b => readPair (replace (bend W a b) W)
  have skew' (a b i j : Idx) : W i j a b = -W i j b a := by
    unfold W expand
    have h (c) : skew (pair E B c) a b = -skew (pair E B c) b a := by
      fin_cases a <;> fin_cases b <;> norm_num [skew]
    have neq (v : Fin 6 → ℝ) : skew (fun k => -v k) i j = -skew v i j := by
      fin_cases i <;> fin_cases j <;> norm_num [skew]
    simp_rw [h]
    exact neq _
  have ha (a b : Idx) : X a b = -X b a := by
    have u (i j) : bend W a b i j = -bend W b a i j := by
      unfold bend
      rw [skew' a b]
      ring
    have v (i j k l) : replace (bend W a b) W i j k l = -replace (bend W b a) W i j k l := by
      simp only [replace,u,neg_mul,← neg_add,Finset.sum_neg_distrib]
    apply Prod.ext <;> funext i j <;> exact v _ _ _ _
  have eq := alternate_eq ha (comm_time E B) (comm_space E B)
  change source (fun a => X a d) = _
  rw [eq]
  exact alternating_source _ (square_symmetric E B).1 (square_symmetric E B).2 d

end TruthMines.Results.VacuumCumulativeContinuation
