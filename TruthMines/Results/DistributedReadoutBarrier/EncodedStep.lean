module
public import TruthMines.Results.DistributedReadoutBarrier.CodedSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Derive the signed-column hypothesis from a physical inverse-decoder contraction. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace CodedMeter

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {M : CodedMeter α β}

omit [Fintype β] in
private theorem sign_change (h : M.valid) (y : Fin M.symbols) (a : α) (x : β) :
    (M.P * M.B true y) a x = M.character x * (M.P * M.B false y) a x := by
  obtain ⟨r,w,A,ht⟩ := h.contract y a x
  rw [ht,ht,mul_sum]
  apply sum_congr rfl
  intro u _
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [mul_left_comm (M.character x), character, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  obtain ⟨lo,hi,_⟩ := modes_verified _ _ _ (h.erasure j) (A u j)
    (M.legs x j) (h.basis_ok j x) (M.report y j)
  split_ifs with hz
  · rw [one_mul]
    exact lo (show M.weight x j < _ by rw [hz]; exact h.pos)
  · rw [neg_one_mul]
    exact hi (Nat.pos_of_ne_zero hz)

omit [Fintype β] in
private theorem absent (h : M.valid) (y : Fin M.symbols) (a : α) (x : β)
    (j : Fin M.blocks) (hp : 0 < M.weight x j) (hl : M.weight x j < M.d) :
    (M.P * M.B false y) a x = 0 := by
  obtain ⟨r,w,A,ht⟩ := h.contract y a x
  rw [ht]
  apply sum_eq_zero
  intro u _
  have he := (modes_verified _ _ _ (h.erasure j) (A u j)
    (M.legs x j) (h.basis_ok j x) (M.report y j)).2.2 hp hl
  simp only [Bool.false_eq_true, ite_false]
  rw [prod_eq_zero (mem_univ j) he, mul_zero]

public theorem certified (h : M.valid) : M.system.valid := by
  classical
  refine ⟨separation _ h.pos,h.project,h.idem,h.gram,?_⟩
  intro y a x
  have hs := sign_change h y a x
  by_cases hw : ∀ j, M.weight x j = 0 ∨ M.d ≤ M.weight x j
  · rcases M.character_values x with he|he
    · rw [he,one_mul] at hs
      exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _, he, hw⟩, hs⟩
    · rw [he,neg_one_mul] at hs
      exact Or.inr (Or.inl ⟨mem_filter.mpr ⟨mem_univ _, he, hw⟩, hs⟩)
  · push Not at hw
    obtain ⟨j,hn,hlt⟩ := hw
    have he := absent h y a x j (Nat.pos_of_ne_zero hn) hlt
    rw [he,mul_zero] at hs
    exact Or.inr (Or.inr ⟨hs,he⟩)

end CodedMeter

end
end TruthMines.Results.DistributedReadoutBarrier
