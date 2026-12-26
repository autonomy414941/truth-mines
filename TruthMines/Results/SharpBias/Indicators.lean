module

public import TruthMines.Results.SharpBias.Fibers
public import Mathlib.FieldTheory.Finite.Basic

/-! Interpolating characteristic functions of the individual fibers. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open Finset
noncomputable section

variable {F K I : Type} [Field F] [Fintype F] [Field K] [Algebra F K] [Fintype I]

def ground (K : Type) [Field K] [Algebra F K] (n : (I → F) → ℕ) (i : I) (w : Points K n) : K :=
  algebraMap F K (w.1 i)

variable {n : (I → F) → ℕ}

theorem fresh (F : Type) [Field F] [Fintype F] [Algebra F K] {Ω : Type} (r s : Ω → K) :
    (r+s)^Fintype.card F = r^Fintype.card F + s^Fintype.card F := by
  obtain ⟨a, hp, he⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP K (ringChar F) := (Algebra.charP_iff F K _).mp inferInstance
  funext w
  simp only [Pi.pow_apply, Pi.add_apply, he, add_pow_char_pow]

omit [Fintype I] in
theorem ground_frob (i : I) : ground K n i ^ Fintype.card F = ground K n i := by
  funext w
  simp only [Pi.pow_apply, ground, ← map_pow, FiniteField.pow_card]

theorem mark_acts [DecidableEq (I → F)] {W : Submodule K (Points K n → K)}
    (h : ∀ i, ground K n i ∈ acts W) (x : I → F) : mark K n x ∈ acts W := by
  let g : I → Points K n → K := fun i =>
    1 - (ground K n i - algebraMap K (Points K n → K) (algebraMap F K (x i))) ^
      (Fintype.card F - 1)
  have he : mark K n x = ∏ i, g i := by
    funext w
    rw [prod_apply]
    by_cases hw : w.1 = x
    · have hpos : Fintype.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
      simp [mark, g, ground, hw, hpos, Pi.algebraMap_apply]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
      have hh := FiniteField.pow_card_sub_one_eq_one (w.1 i - x i) (sub_ne_zero.mpr hi)
      rw [prod_eq_zero (mem_univ i)]
      · simp [mark, hw]
      · simp only [g, ground, Pi.sub_apply, Pi.pow_apply, Pi.algebraMap_apply, Pi.one_apply,
          Algebra.algebraMap_self_apply, ← map_sub, ← map_pow, hh, map_one, sub_self]
  rw [he]
  exact prod_mem fun i _ => sub_mem (one_mem _)
    (pow_mem (sub_mem (h i) ((acts W).algebraMap_mem _)) _)

end
end TruthMines.Results.SharpBias
