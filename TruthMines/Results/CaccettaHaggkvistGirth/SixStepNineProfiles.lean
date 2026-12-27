module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepNineSkeleton

/-!
# Actual input profiles and the low and high parts of a row choice
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine

variable {V : Type*} {D : Digraph V}

theorem bit_or (x y j : ℕ) : bit (x ||| y) j=true ↔ bit x j=true ∨ bit y j=true := by
  simp [bit,Nat.testBit_or]

theorem bit_and (x y j : ℕ) : bit (x &&& y) j=true ↔ bit x j=true ∧ bit y j=true := by
  simp [bit,Nat.testBit_and]

theorem low_bit (x j : ℕ) : bit (x &&& 511) j=true ↔ bit x j=true ∧ j<9 := by
  rw [bit_and]
  have e : (511:ℕ).testBit j = decide (j<9) := Nat.testBit_two_pow_sub_one 9 j
  simp only [bit,e,decide_eq_true_eq]

theorem high_bit (x j : ℕ) : bit (terminalPart x) j=true ↔ 9≤j ∧ bit x j=true := by
  have eq : terminalPart x = 2^9*(x/2^9) := by
    change x-(x &&& (2^9-1))=_
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have hd := Nat.mod_add_div x (2^9)
    omega
  rw [eq]
  simp only [bit,Nat.testBit_two_pow_mul,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_div_two_pow]
  by_cases h : 9≤j
  · simp [h,Nat.sub_add_cancel h]
  · simp [h]

theorem small_bit {x : ℕ} (bound : x<512) {j : ℕ} (hit : bit x j=true) : j<9 := by
  by_contra! hi
  have lb := Nat.ge_two_pow_of_testBit hit
  have up : (2:ℕ)^9≤2^j := Nat.pow_le_pow_right (by decide) hi
  omega

theorem eq_zero_of_bit_false {x : ℕ} (no : ∀ j,bit x j≠true) : x=0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simpa only [Nat.zero_testBit,bit] using Bool.eq_false_iff.mpr (no j)

theorem terminal_index (h : ℕ) {k : ℕ} (hk : 9≤k) (hi : k<ambientSize h) :
    ∃ i,(k,i)∈terminals h := by
  have n : k-9<(starts h).length := by unfold ambientSize at hi; omega
  let i := (starts h)[k-9]
  have hit : (i,k-9)∈(starts h).zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨n,rfl⟩)
  exact ⟨i,List.mem_map.mpr ⟨(i,k-9),hit,by simp [Nat.sub_add_cancel hk]⟩⟩

theorem pair_bits (i j : Index) : bit (pair i.val) j.val=true ↔ j=i ∨ j=i+1 := by
  exact (show ∀ i j : Index, bit (pair i.val) j.val=true ↔ j=i ∨ j=i+1 by decide) i j

namespace Frame

variable (F : Frame D)

/-- The finite list exhausts all possible anchor-input sets of each actual column. -/
theorem input_profile {h : ℕ} (aligned : ∀ i : Index,F.marked i ↔ bit h i.val=true) (y : V) :
    ∃ P∈inputProfiles h, P<512 ∧ ∀ i : Index, bit P i.val=true ↔ D.Adj (F.f i) y := by
  classical
  by_cases doubled : ∃ i,F.double i y
  · obtain ⟨i,hi⟩ := doubled
    have imem : i.val∈starts h := List.mem_filter.mpr
      ⟨List.mem_range.mpr (ZMod.val_lt i),(aligned i).1 ⟨y,hi⟩⟩
    refine ⟨pair i.val,List.mem_append_right _ (List.mem_map.mpr ⟨i.val,imem,rfl⟩),?_,?_⟩
    · exact (show ∀ i : Index, pair i.val<512 by decide) i
    · exact fun j => (pair_bits i j).trans (F.double_inputs hi).symm
  · by_cases someInput : ∃ i,D.Adj (F.f i) y
    · obtain ⟨i,hi⟩ := someInput
      have unique (j : Index) (hj : D.Adj (F.f j) y) : j=i := by
        rcases F.near i j y hi hj with eq|eq|eq
        · exact eq
        · exact (doubled ⟨i,hi,eq ▸ hj⟩).elim
        · exact (doubled ⟨j,hj,(show j+1=i by rw [eq]; ring).symm ▸ hi⟩).elim
      have mem : (1 <<< i.val : ℕ) ∈ nine.map (fun k => (1:ℕ) <<< k) :=
        List.mem_map.mpr ⟨i.val,List.mem_range.mpr (ZMod.val_lt i),rfl⟩
      refine ⟨1 <<< i.val,List.mem_append_left _ (List.mem_append_right _ mem),?_,?_⟩
      · exact (show ∀ i : Index,(1 <<< i.val : ℕ)<512 by decide) i
      · intro j
        rw [bit_one]
        constructor
        · intro eq
          have e : i=j := by
            simpa using congrArg (fun n : ℕ => (n:Index)) eq
          exact e ▸ hi
        · exact fun hj => congrArg ZMod.val (unique j hj).symm
    · refine ⟨0,by simp [inputProfiles],by decide,?_⟩
      intro j
      simp [bit,show ¬ D.Adj (F.f j) y from fun hj => someInput ⟨j,hj⟩]

theorem output_exists (ind : D.independenceAtMostFour) {y : V} (off : ∀ q,y≠F.f q) :
    ∃ q,D.Adj y (F.f q) := by
  obtain ⟨j,hin|hout⟩ := F.covers_four ind off 0
  · exact ⟨_,F.force _ _ hin⟩
  · exact ⟨_,hout⟩

end Frame

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine
