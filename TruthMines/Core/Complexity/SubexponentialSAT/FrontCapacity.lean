module

public import TruthMines.Core.Complexity.SubexponentialSAT.FamilyCompute
public import TruthMines.Core.Complexity.SubexponentialSAT.ReplayRate

/-! Polynomial capacity and non-enumerating time bounds. The
capacity is a proof witness independent of formula satisfiability,
and is never computed by the machine. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage
open BoundedLanguage.Expression LeafRegisters ReplayMachine

theorem packBase_poly (k : ℕ) : PolyBound (fun n => packBase n k) := by unfold packBase; poly_bound

theorem packTime_poly (k : ℕ) : PolyBound (fun n => packTime n k) := by
  unfold packTime
  have hB := packBase_poly k
  have h₁ := ((hB.add (PolyBound.const 1)).mul hB).add (by poly_bound : PolyBound (fun n => 500*(n+10)^2))
  have h₂ := (PolyBound.const 140).mul (h₁.add (PolyBound.const 3))
  exact (((by poly_bound : PolyBound (fun n => 500*(n+10)^2)).add h₂).add
    (by poly_bound : PolyBound (fun n => 501*(n+k+10)*(n+1)))).add (PolyBound.const 8)

theorem packMemory_poly (k : ℕ) : PolyBound (fun n => packMemory n k) := by
  unfold packMemory
  exact (((packBase_poly k).add (PolyBound.const 1)).mul (packBase_poly k)).add (packTime_poly k)

theorem denseBase_poly (k : ℕ) : PolyBound (fun n => denseBase n k) := by
  unfold denseBase
  exact (packMemory_poly k).add (by poly_bound)

theorem denseTime_poly (k : ℕ) : PolyBound (fun n => denseTime n k) := by
  unfold denseTime
  have hP := (PolyBound.const 2).mul ((packMemory_poly k).add (PolyBound.const 1)) |>.mul (packMemory_poly k)
  have hB := (denseBase_poly k).add (PolyBound.const 3)
  have hC := (denseBase_poly k).add (PolyBound.const 2)
  exact ((((hP.add (PolyBound.const 1)).add ((PolyBound.const 50).mul hB)).add
    ((PolyBound.const 60).mul (hB.pow 2))).add (((PolyBound.const 901).mul (hC.pow 3)).mul (by poly_bound)))

theorem denseMemory_poly (k : ℕ) : PolyBound (fun n => denseMemory n k) := by
  unfold denseMemory
  exact (((denseBase_poly k).add (PolyBound.const 1)).mul (denseBase_poly k)).add (denseTime_poly k)

def capacityFunctions (a k q e : ℕ) : List (ℕ→ℕ) :=
  [fun n => packBase n k,fun n => packMemory n k,fun n => (denseMemory n k+1)*denseMemory n k,
   fun n => 2*n+2,fun n => (clauseBase (2*n))^k,fun n => (clauseBase (2*n))^k*(2*n),
   fun n => introBudget a k*(2*n),fun n => k*(2*n),fun _ => k,fun _ => a,fun _ => introBudget a k,
   fun _ => thresholdFor a k,fun n => q*(n+1)^e]

def capacityTerms (a k q e n : ℕ) : List ℕ := (capacityFunctions a k q e).map fun f => f n
def capacity (a k q e n : ℕ) : ℕ := (capacityTerms a k q e n).sum

theorem capacity_poly (a k q e : ℕ) : PolyBound (capacity a k q e) := by
  unfold capacity capacityTerms
  apply LeafRegisters.PolyBound.listSum
  intro f hf
  simp only [capacityFunctions,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst f
  · exact packBase_poly k
  · exact packMemory_poly k
  · exact ((denseMemory_poly k).add (PolyBound.const 1)).mul (denseMemory_poly k)
  all_goals try simp only [clauseBase]
  all_goals poly_bound

structure CapacityBounds (a k q e n B : ℕ) : Prop where
  packBase' : packBase n k≤B
  packMemory' : packMemory n k≤B
  denseMemory' : (denseMemory n k+1)*denseMemory n k≤B
  input : n≤B
  sizes : ∀ d≤n,SizesBound a d k B
  thresholds : ∀ j≤k,thresholdFor a j≤B
  leaf' : ∀ d≤n,q*(d+1)^e≤B

theorem capacity_bounds (a k q e n : ℕ) : CapacityBounds a k q e n (capacity a k q e n) := by
  let B := capacity a k q e n
  have hC (x : ℕ) (h : x∈capacityTerms a k q e n) : x≤B := list_mem_le_sum _ _ h
  have hbase : 2*n+2≤B := hC _ (by simp [capacityTerms,capacityFunctions])
  have hpow : (clauseBase (2*n))^k≤B := hC _ (by simp [capacityTerms,capacityFunctions])
  have hspan : (clauseBase (2*n))^k*(2*n)≤B := hC _ (by simp [capacityTerms,capacityFunctions])
  have hdepth : introBudget a k*(2*n)≤B := hC _ (by simp [capacityTerms,capacityFunctions])
  have hrare : k*(2*n)≤B := hC _ (by simp [capacityTerms,capacityFunctions])
  refine ⟨hC _ (by simp [capacityTerms,capacityFunctions]),hC _ (by simp [capacityTerms,capacityFunctions]),
    hC _ (by simp [capacityTerms,capacityFunctions]),by omega,?_,?_,?_⟩
  · intro d hd
    have hpow' : (clauseBase (2*d))^k≤(clauseBase (2*n))^k := by unfold clauseBase; gcongr
    exact ⟨(by omega : 2*d+2≤2*n+2).trans hbase,hpow'.trans hpow,
      (Nat.mul_le_mul hpow' (Nat.mul_le_mul_left _ hd)).trans hspan,
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)).trans hdepth,
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)).trans hrare,
      hC _ (by simp [capacityTerms,capacityFunctions]),hC _ (by simp [capacityTerms,capacityFunctions]),
      hC _ (by simp [capacityTerms,capacityFunctions])⟩
  · intro j hj
    exact (thresholdFor_mono a hj).trans (hC _ (by simp [capacityTerms,capacityFunctions]))
  · intro d hd
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) _)).trans
      (hC _ (by simp [capacityTerms,capacityFunctions]))

theorem pruneCost_le {B m k : ℕ} (hm : m≤B) :
    RegisterPrune.queryCost B m k≤replayOverhead B B k B := by
  have hChild : RegisterPrune.queryCost B m k≤RegisterReduction.childCost B m k := by unfold RegisterReduction.childCost; omega
  have hReplay : RegisterPrune.queryCost B m k≤RegisterReplay.replayCost B m k :=
    hChild.trans (by unfold RegisterReplay.replayCost; omega)
  have hRoot : RegisterPrune.queryCost B m k≤RegisterReplay.fromRootCost B m k 0 :=
    hReplay.trans (by unfold RegisterReplay.fromRootCost; simp; omega)
  exact (hRoot.trans (show RegisterReplay.fromRootCost B m k 0≤replayOverhead B m k 0 by unfold replayOverhead; omega)).trans
    (replayOverhead_le hm (Nat.zero_le _))

def familyComputeEnvelope (B k : ℕ) : ℕ :=
  (RegisterFamilyInit.codeCost B B+100*(B+3)+3)*B+1+replayOverhead B B k B+BoundedLanguage.stepCost B

theorem familyCompute_le {B d k clauses : ℕ} (hd : 2*d≤B) (hC : clauses≤B) :
    familyComputeCost B d k clauses≤familyComputeEnvelope B k := by
  have hcode : RegisterFamilyInit.codeCost B d≤RegisterFamilyInit.codeCost B B := by
    unfold RegisterFamilyInit.codeCost
    have : d≤B := by omega
    gcongr
  unfold familyComputeCost familyComputeEnvelope
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ le_rfl) (pruneCost_le hd)) le_rfl
  exact Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add hcode le_rfl) le_rfl) hC

theorem familyComputeEnvelope_poly (k : ℕ) : PolyBound (fun B => familyComputeEnvelope B k) := by
  unfold familyComputeEnvelope
  have hCode : PolyBound (fun B => RegisterFamilyInit.codeCost B B) := by unfold RegisterFamilyInit.codeCost; poly_bound
  exact ((((hCode.add (by poly_bound)).add (PolyBound.const 3)).mul PolyBound.id).add (PolyBound.const 1)).add
    (replayOverhead_poly k) |>.add stepCost_poly

theorem familyPrepareCost_poly (p : Stmt Scalar Buffer) (a k : ℕ) :
    PolyBound (fun B => familyPrepareCost p a k B) := by
  unfold familyPrepareCost
  exact ((stepCost_poly.mul (PolyBound.const _)).add (by poly_bound)).add (PolyBound.const 1)

end TruthMines.Core.Complexity.SubexponentialSAT.FrontMachine
