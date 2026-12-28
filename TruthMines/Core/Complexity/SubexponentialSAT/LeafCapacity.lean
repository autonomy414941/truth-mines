module

public import TruthMines.Core.Complexity.SubexponentialSAT.PreparationEnvelope

/-! A polynomial-size natural bound on every runtime scalar and array
used by the leaf routine. The bound is a witness used in the proof;
the machine does not receive or evaluate it. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset

noncomputable def leafCapacityFunctions (k C Q s R c : ℕ) : List (ℕ→ℕ) :=
  let g := 2^s
  let D := (g*g)^Q
  let f : ℕ→ℕ := fun d => (clauseBase (2*d))^k
  let m : ℕ→ℕ := fun d => 2*C*d
  let b : ℕ→ℕ := fun d => 2*m d+1
  let J : ℕ→ℕ := fun d => m d*(2*R)+1
  let P : ℕ→ℕ := fun d => c*(d+1)
  [fun _ => 2,fun _ => Q,fun _ => s,fun _ => g,fun _ => g*g,fun _ => D,fun _ => 2*R+1,
   fun d => 2*m d,fun d => m d*(2*R),b,J,fun _ => c,fun d => d+1,P,fun d => (P d+1)^2,
   f,fun d => f d*(2*d),fun d => Q*f d,fun d => Q*d,fun _ => Q*g,fun d => Q*d*g,
   fun d => 2*(d+1),fun d => 2*(f d+1),
   fun d => Q*(s*(2*(d+1)))+Q*(s*(2*(f d+1))),
   fun _ => fixedLoadsBound (coefficientPayload Q g R (by positivity)),
   fun _ => ((Q*D)*D)*(2*R+1),fun _ => 2*(2*D+1),fun d => g*b d,
   fun _ => (exceptionalModes (Fin g) Q R).card,
   fun d => measureWordSize g Q (b d) R,fun d => Q*J d,
   fun _ => localScale (α:=Fin g) (Q:=Q) R,fun _ => fallbackBudget k C Q s,fun d => 2*d+2]

noncomputable def leafCapacityTerms (k C Q s R c d : ℕ) : List ℕ :=
  (leafCapacityFunctions k C Q s R c).map fun f => f d

noncomputable def leafCapacity (k C Q s R c d : ℕ) : ℕ :=
  (leafCapacityTerms k C Q s R c d).sum

theorem PolyBound.listSum (fs : List (ℕ→ℕ)) (h : ∀ f∈fs,PolyBound f) :
    PolyBound (fun d => (fs.map fun f => f d).sum) := by
  induction fs with
  | nil => simpa using PolyBound.const 0
  | cons f fs ih =>
    have hf := h f (by simp)
    have hfs := ih (fun g hg => h g (by simp [hg]))
    simpa only [List.map_cons,List.sum_cons] using hf.add hfs

theorem leafCapacity_poly (k C Q s R c : ℕ) : PolyBound (leafCapacity k C Q s R c) := by
  unfold leafCapacity leafCapacityTerms
  apply PolyBound.listSum
  intro q hq
  simp only [leafCapacityFunctions,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst q
  all_goals try simp only [clauseBase,measureWordSize]
  all_goals poly_bound

theorem leafBounds_of_capacity {k C Q s R c d m B : ℕ} (hQ : 0<Q) (hm : m≤2*C*d)
    (hB : leafCapacity k C Q s R c d≤B) :
    LeafBounds d k C Q s R c m B := by
  let g := 2^s
  let D := (g*g)^Q
  let f := (clauseBase (2*d))^k
  let mmax := 2*C*d
  let bmax := 2*mmax+1
  let Jmax := mmax*(2*R)+1
  let P := c*(d+1)
  have hCap (x : ℕ) (hx : x∈leafCapacityTerms k C Q s R c d) : x≤B :=
    (list_mem_le_sum _ _ hx).trans hB
  have h2 : 2≤B := hCap _ (by simp [leafCapacityTerms,leafCapacityFunctions])
  have hb : copyBudget Q g m≤bmax := by
    unfold copyBudget bmax
    exact Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ hm)) _
  have hJ : interpolationOrder Q R m≤Jmax := by
    unfold interpolationOrder Jmax
    exact Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ hm)) _
  have hSetup : SizeSetupBounds Q g R c d m B := by
    refine ⟨h2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact hCap D (by simp [leafCapacityTerms,leafCapacityFunctions,D,g])
    · exact hCap _ (by simp [leafCapacityTerms,leafCapacityFunctions])
    · exact (Nat.le_succ _).trans (hCap (2*R+1) (by simp [leafCapacityTerms,leafCapacityFunctions]))
    · exact (Nat.mul_le_mul_left _ hm).trans (hCap (2*mmax) (by simp [leafCapacityTerms,leafCapacityFunctions,mmax]))
    · exact (Nat.mul_le_mul_right _ hm).trans (hCap (mmax*(2*R)) (by simp [leafCapacityTerms,leafCapacityFunctions,mmax]))
    · exact hb.trans (hCap bmax (by simp [leafCapacityTerms,leafCapacityFunctions,bmax,mmax]))
    · exact hJ.trans (hCap Jmax (by simp [leafCapacityTerms,leafCapacityFunctions,Jmax,mmax]))
    · exact hCap _ (by simp [leafCapacityTerms,leafCapacityFunctions])
    · exact hCap _ (by simp [leafCapacityTerms,leafCapacityFunctions])
    · exact hCap P (by simp [leafCapacityTerms,leafCapacityFunctions,P])
  have hSchedule : ScheduleBounds d k Q s B := by
    refine ⟨hQ,hSetup.boundQ,?_,?_,?_,hSetup.boundD,h2,?_,?_,?_,?_⟩
    · exact hCap _ (by simp [leafCapacityTerms,leafCapacityFunctions])
    · exact hCap g (by simp [leafCapacityTerms,leafCapacityFunctions,g])
    · exact hCap (g*g) (by simp [leafCapacityTerms,leafCapacityFunctions,g])
    · exact hCap (Q*d) (by simp [leafCapacityTerms,leafCapacityFunctions])
    · exact hCap (Q*f) (by simp [leafCapacityTerms,leafCapacityFunctions,f])
    · exact hCap (Q*g) (by simp [leafCapacityTerms,leafCapacityFunctions,g])
    · exact hCap (Q*d*g) (by simp [leafCapacityTerms,leafCapacityFunctions,g])
  have hGrouped : GroupedBounds d k Q s R c m B := by
    refine ⟨hSetup,hSchedule,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact hCap (2*(d+1)) (by simp [leafCapacityTerms,leafCapacityFunctions])
    · exact hCap (2*(f+1)) (by simp [leafCapacityTerms,leafCapacityFunctions,f])
    · exact hCap (Q*(s*(2*(d+1)))+Q*(s*(2*(f+1)))) (by simp [leafCapacityTerms,leafCapacityFunctions,f])
    · exact hCap (fixedLoadsBound (coefficientPayload Q g R (by positivity))) (by simp [leafCapacityTerms,leafCapacityFunctions,g])
    · exact hCap (((Q*D)*D)*(2*R+1)) (by simp [leafCapacityTerms,leafCapacityFunctions,D,g])
    · exact hCap (2*R+1) (by simp [leafCapacityTerms,leafCapacityFunctions])
    · exact hCap (2*(2*D+1)) (by simp [leafCapacityTerms,leafCapacityFunctions,D,g])
    · exact (Nat.mul_le_mul_left _ hb).trans (hCap (g*bmax) (by simp [leafCapacityTerms,leafCapacityFunctions,g,bmax,mmax]))
    · exact hCap ((exceptionalModes (Fin g) Q R).card) (by simp [leafCapacityTerms,leafCapacityFunctions,g])
    · have hWord : measureWordSize g Q (copyBudget Q g m) R≤measureWordSize g Q bmax R := by unfold measureWordSize; gcongr
      exact hWord.trans (hCap (measureWordSize g Q bmax R) (by simp [leafCapacityTerms,leafCapacityFunctions,g,bmax,mmax]))
    · exact (Nat.mul_le_mul_left _ hJ).trans (hCap (Q*Jmax) (by simp [leafCapacityTerms,leafCapacityFunctions,Jmax,mmax]))
    · exact hCap (localScale (α:=Fin g) (Q:=Q) R) (by simp [leafCapacityTerms,leafCapacityFunctions,g])
    · exact hCap ((P+1)^2) (by simp [leafCapacityTerms,leafCapacityFunctions,P])
  exact ⟨hGrouped,hCap (2*d+2) (by simp [leafCapacityTerms,leafCapacityFunctions]),hCap (fallbackBudget k C Q s) (by simp [leafCapacityTerms,leafCapacityFunctions])⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
