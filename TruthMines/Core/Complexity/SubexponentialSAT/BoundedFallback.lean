module

public import TruthMines.Core.Complexity.SubexponentialSAT.CountPlan
public import TruthMines.Core.Complexity.SubexponentialSAT.RadixSupport

/-! Small-incidence direct fallback can enumerate bounded-weight
binary words on the entire dense variable set. No compressed variable
map is required at this stage. The fixed support limit retains an
arbitrarily small exponential rate by the existing support bound. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification
open scoped BigOperators Classical

def encodeAssignment {d : ℕ} (x : Fin d→Bool) : List ℕ := List.ofFn fun i => (x i).toNat

def decodeAssignment {d : ℕ} (xs : List ℕ) : Fin d→Bool :=
  fun i => decide (xs[i.val]?.getD 0=1)

@[simp] theorem decode_encodeAssignment {d : ℕ} (x : Fin d→Bool) :
    decodeAssignment (encodeAssignment x)=x := by
  funext i
  unfold decodeAssignment encodeAssignment
  rw [List.getElem?_eq_getElem (by simp : i.val < (List.ofFn fun j => (x j).toNat).length),
    Option.getD_some,List.getElem_ofFn]
  cases x i <;> rfl

theorem encodeAssignment_valid {d : ℕ} (x : Fin d→Bool) :
    radixValid 2 (encodeAssignment x) := by
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  cases x i <;> decide

theorem encodeAssignment_weight {d : ℕ} (x : Fin d→Bool) :
    radixWeight (encodeAssignment x)=(univ.filter fun i => x i=true).card := by
  rw [encodeAssignment,radixWeight_ofFn]
  have he (i : Fin d) : digitWeight (x i).toNat=if x i=true then 1 else 0 := by
    cases x i <;> rfl
  simp_rw [he]
  simp

theorem boundedWeight_search_correct {d : ℕ} (G : ClauseFamily (Fin d×Bool)) (R : ℕ)
    (hR : (familyVars G).card≤R) :
    (∃ xs∈validRadixWords 2 d R,Covers G (trueLiterals (decodeAssignment xs))) ↔
      ∃ x : Fin d→Bool,Covers G (trueLiterals x) := by
  constructor
  · rintro ⟨xs,_,hx⟩; exact ⟨decodeAssignment xs,hx⟩
  · rintro ⟨x,hx⟩
    let y := extendFamily G (fun v => x v.val)
    have hy : Covers G (trueLiterals y) := by
      intro c hc
      obtain ⟨l,hl,hxl⟩ := hx c hc
      refine ⟨l,hl,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      have he := (mem_filter.mp hxl).2
      simpa [y,extendFamily,familyVars_mem hc hl] using he
    have hs : (univ.filter fun i : Fin d => y i=true)⊆familyVars G := by
      intro i hi
      by_contra hn
      have he := (mem_filter.mp hi).2
      simp [y,extendFamily,hn] at he
    refine ⟨encodeAssignment y,mem_validRadixWords.mpr ⟨encodeAssignment_valid y,by simp [encodeAssignment],?_⟩,?_⟩
    · rw [encodeAssignment_weight]
      exact (card_le_card hs).trans hR
    · simpa using hy

theorem boundedWeight_fallback_rate (R : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ,0 < A ∧ ∀ d : ℕ,((validRadixWords 2 d R).card : ℝ)≤A*Real.exp (ε*d) := by
  let a : ℝ := min (ε/2) 1
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a≤1 := min_le_right _ _
  have haε : 2*a≤ε := by have := min_le_left (ε/2) (1:ℝ); unfold a; linarith
  let A := Real.exp ((R : ℝ)*(-Real.log a))
  refine ⟨A,Real.exp_pos _,fun d => ?_⟩
  have hsub : validRadixWords 2 d R⊆validRadixWords 3 d R := by
    intro xs hx
    obtain ⟨hv,hl,hw⟩ := mem_validRadixWords.mp hx
    exact mem_validRadixWords.mpr ⟨fun v hv' => (hv v hv').trans (by decide),hl,hw⟩
  have hc := (card_le_card hsub).trans (validRadixWords_ternary_card_le d R)
  calc
    _ ≤ (smallSupportPairs (Fin d) R : ℝ) := by exact_mod_cast hc
    _ ≤ Real.exp (2*a*d+(R:ℝ)*(-Real.log a)) := by
      simpa using smallSupportPairs_le_exp (V:=Fin d) R a ha ha1
    _ ≤ A*Real.exp (ε*d) := by
      change Real.exp _≤Real.exp ((R:ℝ)*(-Real.log a))*Real.exp (ε*d)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right haε (show (0:ℝ)≤d by positivity)
      linarith

end TruthMines.Core.Complexity.SubexponentialSAT
