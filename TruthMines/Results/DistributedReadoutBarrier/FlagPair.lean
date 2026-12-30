module
public import TruthMines.Results.DistributedReadoutBarrier.InterlaceProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A simultaneous pair of opposite sign interpolations. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Interlace

variable {β : Type} [Fintype β] [DecidableEq β]


variable {C : Hidden β} {F : Finset (Fin C.ports)} {f g : Op β} {a : ℝ}

public theorem conjugate (h : C.solution F f) : C.solution F fᴴ := by
  rw [Hidden.solution,Matrix.conjTranspose_conjTranspose]
  refine ⟨h.2.1,h.1,?_,?_,?_⟩
  · intro x hx
    have he := congrArg (fun y => fᴴ *ᵥ y) (h.2.2.1 x hx)
    simp only [Matrix.mulVec_mulVec,h.1,Matrix.one_mulVec] at he
    exact he.symm
  · intro x hx
    have he := congrArg (fun y => fᴴ *ᵥ y) (h.2.2.2.1 x hx)
    simp only [Matrix.mulVec_mulVec,h.1,Matrix.one_mulVec,Matrix.mulVec_neg] at he
    exact neg_eq_iff_eq_neg.mp he.symm
  · intro A ha
    have he := congrArg Matrix.conjTranspose (h.2.2.2.2 A ha)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,ha.1.eq] at he
    exact he.symm

private theorem nested_commute (hc : C.valid) (hf : F.card ≤ 1) (i j : ℕ) :
    proj (level C ∅ i) * proj (level C F j) = proj (level C F j) * proj (level C ∅ i) := by
  rcases le_or_gt i j with hij|hij
  · have he := (grows C ∅ hij).trans (lower hc F j)
    rw [absorbs' he,absorbs he]
  · have he := (upper hf j).trans (grows C ∅ hij)
    rw [absorbs he,absorbs' he]

private theorem flag_commute (hc : C.valid) (hf : F.card ≤ 1) (n m : ℕ) (a b : ℕ → ℂ) :
    phaseFlag (level C ∅) n a * phaseFlag (level C F) m b =
      phaseFlag (level C F) m b * phaseFlag (level C ∅) n a := by
  have he (i : ℕ) : proj (level C ∅ i) * phaseFlag (level C F) m b =
      phaseFlag (level C F) m b * proj (level C ∅ i) := by
    rw [phaseFlag, Matrix.mul_add,Matrix.add_mul, Matrix.mul_one,Matrix.one_mul,
      Matrix.mul_sum,Matrix.sum_mul]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Matrix.mul_smul,Matrix.smul_mul,nested_commute hc hf]
  rw [phaseFlag, Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    Matrix.sum_mul,Matrix.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_smul,Matrix.smul_mul,he]

public theorem pair (h : C.valid) :
    ∃ f : Op β, C.solution ∅ f ∧ ∀ F : Finset (Fin C.ports), F.card ≤ 1 →
      ∃ g : Op β, C.solution F g ∧ f*g = g*f ∧ ∀ x,
        vectorNormSq (f *ᵥ x - g *ᵥ x) ≤ chord C.q ^ 2 * vectorNormSq x := by
  let n := C.q
  let S := level C ∅
  let U := phaseFlag S (n+1) (oddPhase n)
  have hs := grows C ∅
  have hn : 0 < n := h.1
  refine ⟨U,permitted h (by simp [n]) (odd_begin n) (odd_end n) (odd_norm n),?_⟩
  intro F hF
  refine ⟨phaseFlag (level C F) n (evenPhase n),permitted h (by unfold n; omega)
    (even_begin n) (even_end hn) (even_norm n),flag_commute h hF _ _ _ _,?_⟩
  apply diff_bound (flag_square hs (grows C F) (lower h F) (upper hF) hn)
  exact diff_projector (hs (Nat.zero_le _))

end Interlace

end
end TruthMines.Results.DistributedReadoutBarrier
