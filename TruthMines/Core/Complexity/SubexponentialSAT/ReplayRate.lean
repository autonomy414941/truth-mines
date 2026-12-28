module

public import TruthMines.Core.Complexity.SubexponentialSAT.ReplayAll

/-! Quantitative composition of the actual sparse mask search and the
actual grouped evaluator, allocating half of the exponential rate to
each. All register and array magnitudes are polynomial witnesses. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ReplayMachine

open Finset Sparsification FiniteStackTM2.Structured
open BoundedLanguage.Expression LeafRegisters RegisterBinary
open scoped Classical

def replayOverhead (B m k D : ℕ) : ℕ :=
  RegisterReplay.fromRootCost B m k D+2*B+5+120*(D+4)*(D+1)+1

theorem replayVisitCost_eq (B m k D W : ℕ) :
    replayVisitCost B m k D W=replayOverhead B m k D+BoundedLanguage.stepCost B*W := by
  unfold replayVisitCost replayOverhead
  ring

theorem replayOverhead_le {B m k D : ℕ} (hm : m≤B) (hD : D≤B) :
    replayOverhead B m k D≤replayOverhead B B k B := by
  simp only [replayOverhead,RegisterReplay.fromRootCost,RegisterReplay.replayCost,
    RegisterReduction.findCost,RegisterFlower.pairCost,RegisterFlower.stepCost,RegisterCountQuery.countCost,
    RegisterFamilyCount.stepCost,RegisterCompareAt.atCost,RegisterClauseCompare.compareCost,
    RegisterReduction.childCost,RegisterReduction.branchAddCost,RegisterAddDifference.addCost,RegisterDifferenceQuery.diffCost,
    RegisterPetalAddition.queryCost,RegisterPetalAddition.stepCost,RegisterPrune.queryCost,RegisterPrune.stepCost]
  gcongr

theorem replayOverhead_poly (k : ℕ) : PolyBound (fun B => replayOverhead B B k B) := by
  have hCmp : PolyBound (fun B => RegisterClauseCompare.compareCost B B k) := by unfold RegisterClauseCompare.compareCost; poly_bound
  have hAt : PolyBound (fun B => RegisterCompareAt.atCost B B k) := by
    unfold RegisterCompareAt.atCost
    exact hCmp.add (by poly_bound)
  have hCntStep : PolyBound (fun B => RegisterFamilyCount.stepCost B B k) := by
    unfold RegisterFamilyCount.stepCost
    exact hAt.add (by poly_bound)
  have hCount : PolyBound (fun B => RegisterCountQuery.countCost B B k) := by
    unfold RegisterCountQuery.countCost
    exact ((by poly_bound : PolyBound (fun B => 30*(B+3))).add
      ((hCntStep.add (PolyBound.const 3)).mul PolyBound.id)).add (PolyBound.const 1)
  have hFlStep : PolyBound (fun B => RegisterFlower.stepCost B B k) := by
    unfold RegisterFlower.stepCost
    exact hCount.add (by poly_bound)
  have hPair : PolyBound (fun B => RegisterFlower.pairCost B B k) := by
    unfold RegisterFlower.pairCost
    exact ((by poly_bound : PolyBound (fun B => 50*(B+3))).add
      ((hFlStep.add (PolyBound.const 3)).mul PolyBound.id)).add (PolyBound.const 1)
  have hFind : PolyBound (fun B => RegisterReduction.findCost B B k) := by
    unfold RegisterReduction.findCost
    exact ((by poly_bound : PolyBound (fun B => 2*B+1)).add
      ((hPair.add (PolyBound.const 2)).mul (PolyBound.const _))).add (PolyBound.const 1)
  have hDiff : PolyBound (fun B => RegisterDifferenceQuery.diffCost B B k) := by unfold RegisterDifferenceQuery.diffCost; poly_bound
  have hAdd : PolyBound (fun B => RegisterAddDifference.addCost B B k) := by
    unfold RegisterAddDifference.addCost
    exact hDiff.add (by poly_bound)
  have hPetalStep : PolyBound (fun B => RegisterPetalAddition.stepCost B B k) := by
    unfold RegisterPetalAddition.stepCost
    exact (hAt.add hAdd).add (by poly_bound)
  have hPetal : PolyBound (fun B => RegisterPetalAddition.queryCost B B k) := by
    unfold RegisterPetalAddition.queryCost
    exact ((by poly_bound : PolyBound (fun B => 20*(B+3))).add
      ((hPetalStep.add (PolyBound.const 3)).mul PolyBound.id)).add (PolyBound.const 1)
  have hPruneStep : PolyBound (fun B => RegisterPrune.stepCost B B k) := by
    unfold RegisterPrune.stepCost
    exact hCount.add (by poly_bound)
  have hPrune : PolyBound (fun B => RegisterPrune.queryCost B B k) := by
    unfold RegisterPrune.queryCost
    exact ((by poly_bound : PolyBound (fun B => 20*(B+3))).add
      ((hPruneStep.add (PolyBound.const 3)).mul PolyBound.id)).add (PolyBound.const 1)
  have hBranch : PolyBound (fun B => RegisterReduction.branchAddCost B B k) := by
    unfold RegisterReduction.branchAddCost
    exact (hAdd.add hPetal).add (by poly_bound)
  have hChild : PolyBound (fun B => RegisterReduction.childCost B B k) := by
    unfold RegisterReduction.childCost
    exact (((by poly_bound : PolyBound (fun B => 20*(B+3)+(60*(B+3)+3)*B+1))).add hBranch).add hPrune
  have hReplay : PolyBound (fun B => RegisterReplay.replayCost B B k) := by
    unfold RegisterReplay.replayCost
    exact (hFind.add hChild).add (by poly_bound)
  have hRoot : PolyBound (fun B => RegisterReplay.fromRootCost B B k B) := by
    unfold RegisterReplay.fromRootCost
    exact (((by poly_bound : PolyBound (fun B => 20*(B+3)+(60*(B+3)+3)*B+1+30*(B+3))).add
      (hReplay.mul (by poly_bound))).add (PolyBound.const 1))
  unfold replayOverhead
  exact ((((hRoot.add (by poly_bound)).add (PolyBound.const 5)).add (by poly_bound)).add (PolyBound.const 1))

theorem stepCost_poly : PolyBound BoundedLanguage.stepCost := by
  unfold BoundedLanguage.stepCost RegisterBinary.assignCost RegisterBinary.coreCost
  poly_bound

variable {U V : Type} [DecidableEq U] [DecidableEq V]

theorem exists_replayAll_rate (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ a s v c e : ℕ,∃ A : ℝ,1<a ∧ 2≤v ∧ 0<c ∧ 0<A ∧
      let C := ∑ j∈Icc 1 k,thresholdFor a (j-1)
      let p := leafDecide k C (v^4) s (v^3) c
      ∀ {d B : ℕ} (G : ClauseFamily (Fin d×Bool)) (_hw : ∀ c∈G,c.card≤k) (_hn : ∀ c∈G,c.Nonempty)
      (T : Tree (thresholdFor a) (prune (indexedFamily G))) (_hT : canonicalTree (k:=k) T)
      (_hTBound : ∀ j≤k,thresholdFor a j≤B) (_hk : k≤B) (_hCap : (clauseBase (2*d))^k≤B)
      (_hm : 2*d+2≤B) (_hD : introBudget a k*(2*d)≤B) (_hR : k*(2*d)/a≤B)
      (_hLeaf : leafCapacity k C (v^4) s (v^3) c d≤B)
      (M : Registers (ScalarBank p U) (ArrayBank V))
      (_hReady : RegisterCarry.ReadyMask (enumRoles p) mask (maskLength p)
        (introBudget a k*(2*d)) (k*(2*d)/a) (List.replicate (introBudget a k*(2*d)) false) M)
      (_hM : ReplayData p k B T [] M),
      ∃ N t,MixedMachine.Run B (replayAll p k a) M N t ∧ PayloadBound p B N ∧
        N.scalar (found p)=(if ∃ x : Fin d→Bool,Covers G (trueLiterals x) then 1 else 0) ∧
        (t : ℝ)≤A*((B:ℝ)+1)^e*Real.exp (ε*d) := by
  obtain ⟨a,ha,hMasks⟩ := exists_replay_rate k (ε/4) (by positivity)
  let C := ∑ j∈Icc 1 k,thresholdFor a (j-1)
  obtain ⟨s,v,c,e,A,hv,hc,hA,hLeafRate⟩ := exists_leafDecide_rate k C (ε/2) (by positivity)
  let p := leafDecide k C (v^4) s (v^3) c
  let poly (B : ℕ) := replayOverhead B B k B+BoundedLanguage.stepCost B*((B+1)^e+1)+1
  have hp : PolyBound poly := ((replayOverhead_poly k).add (stepCost_poly.mul (by poly_bound))).add (PolyBound.const 1)
  obtain ⟨q,E,hq⟩ := hp
  refine ⟨a,s,v,c,E,(A+2)*((q:ℝ)+1),ha,hv,hc,by positivity,?_⟩
  dsimp only
  intro d B G hw hn T hT hTBound hk hCap hm hD hR hLeaf M hReady hM
  let X := Real.exp ((ε/2)*d)
  let Z := A*((B:ℝ)+1)^e*X
  let W := ⌈Z⌉₊
  have hX : 1≤X := Real.one_le_exp (by positivity)
  have hZ : 0≤Z := by positivity
  have hLaw : LeafLaw p d k C B W := by
    intro F hW hO L hL
    obtain ⟨N,t,hN,hNB,hFound,ht⟩ := hLeafRate F hW hO L hL hLeaf
    refine ⟨N,t,?_,hN,hNB,hFound⟩
    exact_mod_cast ht.trans (Nat.le_ceil Z)
  obtain ⟨N,t,ht,hN,hNB,hFound⟩ := replayAll_exec ha hT hw hn hTBound hk hCap hm hD hR hLaw hReady hM
  have hO := replayOverhead_le (k:=k) (show 2*d≤B by omega) hD
  have hO' : (replayOverhead B (2*d) k (introBudget a k*(2*d)) : ℝ)≤replayOverhead B B k B := by exact_mod_cast hO
  have hW : (W:ℝ)≤Z+1 := (Nat.ceil_lt_add_one hZ).le
  let R := replayVisitCost B (2*d) k (introBudget a k*(2*d)) W
  have hR' : (R:ℝ)≤(A+1)*(poly B:ℝ)*X := by
    unfold R
    rw [replayVisitCost_eq,Nat.cast_add,Nat.cast_mul]
    have hW' : (W:ℝ)≤(A+1)*(((B:ℝ)+1)^e+1)*X := by
      calc
        _ ≤ Z+1 := hW
        _ = A*((B:ℝ)+1)^e*X+1 := rfl
        _ ≤ A*((B:ℝ)+1)^e*X+X := add_le_add le_rfl hX
        _ ≤ (A+1)*((B:ℝ)+1)^e*X+(A+1)*X := add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : A≤A+1) (by positivity)) (by positivity))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℝ)≤A+1 by linarith) (by positivity : 0≤X))
        _ = _ := by ring
    have hO'' : (replayOverhead B B k B : ℝ)≤(A+1)*(replayOverhead B B k B : ℝ)*X := by
      have hh : 1≤(A+1)*X := by
        simpa only [one_mul] using mul_le_mul (show (1:ℝ)≤A+1 by linarith) hX (by norm_num) (by positivity)
      calc
        _ = 1*(replayOverhead B B k B : ℝ) := by ring
        _ ≤ ((A+1)*X)*(replayOverhead B B k B : ℝ) := mul_le_mul_of_nonneg_right hh (by positivity)
        _ = _ := by ring
    have hEq : (poly B:ℝ)= (replayOverhead B B k B : ℝ)+
        (BoundedLanguage.stepCost B:ℝ)*(((B:ℝ)+1)^e+1)+1 := by unfold poly; push_cast; rfl
    rw [hEq]
    calc
      _ ≤ (A+1)*(replayOverhead B B k B : ℝ)*X+
          (BoundedLanguage.stepCost B:ℝ)*((A+1)*(((B:ℝ)+1)^e+1)*X) :=
        add_le_add (hO'.trans hO'') (mul_le_mul_of_nonneg_left hW' (by positivity))
      _ = (A+1)*((replayOverhead B B k B : ℝ)+(BoundedLanguage.stepCost B:ℝ)*(((B:ℝ)+1)^e+1))*X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) (by positivity)) (by positivity)
  have hMasks' : ((replayMasks (introBudget a k*(2*d)) (k*(2*d)/a)).card:ℝ)≤X := by
    have hh := hMasks (2*d)
    push_cast at hh
    simpa only [X,show ε/4*(2*(d:ℝ))=ε/2*d by ring] using hh
  have hExp : X*X=Real.exp (ε*d) := by unfold X; rw [←Real.exp_add]; congr 1; ring
  have hPos : 1≤(poly B:ℝ) := by exact_mod_cast (show 1≤poly B by unfold poly; omega)
  have hPoly : (poly B:ℝ)≤(q:ℝ)*((B:ℝ)+1)^E := by exact_mod_cast hq B
  refine ⟨N,t,hN,hNB,hFound,?_⟩
  calc
    (t:ℝ)≤(R:ℝ)*((replayMasks (introBudget a k*(2*d)) (k*(2*d)/a)).card:ℝ)+1 := by exact_mod_cast ht
    _ ≤ ((A+1)*(poly B:ℝ)*X)*X+1 := add_le_add
      (mul_le_mul hR' hMasks' (by positivity) (by positivity)) le_rfl
    _ = (A+1)*(poly B:ℝ)*(X*X)+1 := by ring
    _ ≤ (A+2)*(poly B:ℝ)*(X*X) := by
      have hXX : 1≤X*X := by simpa only [one_mul] using mul_le_mul hX hX (by norm_num) (by positivity)
      have hh : 1≤(poly B:ℝ)*(X*X) := by
        simpa only [one_mul] using mul_le_mul hPos hXX (by norm_num) (by positivity)
      calc
        _ ≤ (A+1)*(poly B:ℝ)*(X*X)+(poly B:ℝ)*(X*X) := add_le_add le_rfl hh
        _ = _ := by ring
    _ ≤ (A+2)*((q:ℝ)+1)*((B:ℝ)+1)^E*Real.exp (ε*d) := by
      rw [hExp]
      have hh : (poly B:ℝ)≤((q:ℝ)+1)*((B:ℝ)+1)^E := hPoly.trans (by gcongr; linarith)
      calc
        _ ≤ (A+2)*(((q:ℝ)+1)*((B:ℝ)+1)^E)*Real.exp (ε*d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
        _ = _ := by ring

end TruthMines.Core.Complexity.SubexponentialSAT.ReplayMachine
