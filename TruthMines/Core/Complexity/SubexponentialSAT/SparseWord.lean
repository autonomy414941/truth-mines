module

public import TruthMines.Core.Complexity.SubexponentialSAT.SparseReplay
public import Mathlib.Data.List.Count

/-! Carry-based enumeration of bounded-weight binary words. It skips
invalid words rather than generating all exponential masks first.
All comparisons of binary values below are mathematical correctness
arguments; the procedure itself scans only the bits and free capacity. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

/-- Least-significant bit first. -/
def binaryValue : List Bool → ℕ
  | [] => 0
  | b::bs => b.toNat+2*binaryValue bs

/-- Increment a bounded-weight word, using the number of unused ones
as the only arithmetic counter. The first valid zero bit is set; all
lower bits are cleared as part of the carry. -/
def sparseSuccessor (free : ℕ) : List Bool → Option (List Bool × ℕ)
  | [] => none
  | true::bs => (sparseSuccessor (free+1) bs).map fun (ys,r) => (false::ys,r)
  | false::bs => if free = 0 then
      (sparseSuccessor free bs).map fun (ys,r) => (false::ys,r)
    else some (true::bs,free-1)

theorem binaryValue_injective_of_length {xs ys : List Bool} (h : xs.length = ys.length)
    (hv : binaryValue xs = binaryValue ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
        have hl : xs.length = ys.length := by simpa using h
        cases x <;> cases y <;> simp [binaryValue] at hv
        · simp [ih hl (by omega)]
        · omega
        · omega
        · simp [ih hl (by omega)]

/-- The carry finds the least larger valid binary word, with unchanged
length and the correct new unused capacity. -/
theorem sparseSuccessor_correct (xs : List Bool) (free : ℕ) :
    match sparseSuccessor free xs with
    | none => ∀ ys : List Bool, ys.length = xs.length →
        ys.count true ≤ xs.count true+free → binaryValue ys ≤ binaryValue xs
    | some (ys,r) =>
        ys.length = xs.length ∧ ys.count true+r = xs.count true+free ∧
        binaryValue xs < binaryValue ys ∧
        ∀ zs : List Bool, zs.length = xs.length →
          zs.count true ≤ xs.count true+free → binaryValue xs < binaryValue zs →
          binaryValue ys ≤ binaryValue zs := by
  induction xs generalizing free with
  | nil =>
      simp only [sparseSuccessor]
      intro ys hy _
      have he : ys = [] := List.length_eq_zero_iff.mp (by simpa using hy)
      simp [he,binaryValue]
  | cons x xs ih =>
      cases x with
      | false =>
        by_cases hf : free = 0
        · subst free
          have h := ih 0
          cases hs : sparseSuccessor 0 xs with
          | none =>
            rw [hs] at h
            simp only [sparseSuccessor,hs,Option.map_none]
            intro ys hy hyc
            cases ys with
            | nil => simp [binaryValue]
            | cons y ys =>
              have hl : ys.length = xs.length := by simpa using hy
              cases y <;> simp [binaryValue] at *
              · exact h ys hl hyc
              · have hb := h ys hl (by omega)
                by_contra hcontra
                have he : binaryValue xs = binaryValue ys := by omega
                have he' := binaryValue_injective_of_length hl.symm he
                rw [← he'] at hyc
                omega
          | some pair =>
            rcases pair with ⟨ys,r⟩
            rw [hs] at h
            obtain ⟨hl,hc,hv,hm⟩ := h
            simp only [sparseSuccessor,hs,Option.map_some]
            refine ⟨by simp [hl],by simpa using hc,by simp [binaryValue]; omega,?_⟩
            intro zs hz hzc hvz
            cases zs with
            | nil => simp at hz
            | cons z zs =>
              have hz' : zs.length = xs.length := by simpa using hz
              cases z <;> simp [binaryValue] at *
              · have hh := hm zs hz' (by omega) (by omega); omega
              · have hh : binaryValue xs < binaryValue zs := by
                  by_contra hn
                  have he : binaryValue zs = binaryValue xs := by omega
                  have he' := binaryValue_injective_of_length hz' he
                  rw [he'] at hzc
                  omega
                have hmin := hm zs hz' (by omega) hh
                omega
        · simp only [sparseSuccessor,ite_eq_right hf]
          refine ⟨rfl,by simp; omega,by simp [binaryValue],?_⟩
          intro zs _ _ hz
          simp [binaryValue] at hz ⊢
          omega
      | true =>
        have h := ih (free+1)
        cases hs : sparseSuccessor (free+1) xs with
        | none =>
            rw [hs] at h
            simp only [sparseSuccessor,hs,Option.map_none]
            intro ys hy hyc
            cases ys with
            | nil => simp [binaryValue]
            | cons y ys =>
              have hl : ys.length = xs.length := by simpa using hy
              cases y <;> simp [binaryValue] at *
              · have hh := h ys hl (by omega); omega
              · have hh := h ys hl (by omega); omega
        | some pair =>
            rcases pair with ⟨ys,r⟩
            rw [hs] at h
            obtain ⟨hl,hc,hv,hm⟩ := h
            simp only [sparseSuccessor,hs,Option.map_some]
            refine ⟨by simp [hl],by simp; omega,by simp [binaryValue]; omega,?_⟩
            intro zs hz hzc hvz
            cases zs with
            | nil => simp at hz
            | cons z zs =>
              have hz' : zs.length = xs.length := by simpa using hz
              cases z <;> simp [binaryValue] at *
              · have hh := hm zs hz' (by omega) (by omega); omega
              · have hh := hm zs hz' (by omega) (by omega); omega

/-- For the initial all-zero word, the free capacity equals the
maximum permitted weight. -/
theorem sparseSuccessor_count {xs ys : List Bool} {free r : ℕ}
    (h : sparseSuccessor free xs = some (ys,r)) :
    ys.length = xs.length ∧ ys.count true+r = xs.count true+free ∧
      binaryValue xs < binaryValue ys := by
  have hh := sparseSuccessor_correct xs free
  rw [h] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

end TruthMines.Core.Complexity.SubexponentialSAT
