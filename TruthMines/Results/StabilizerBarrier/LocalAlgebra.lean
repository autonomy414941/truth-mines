module

public import TruthMines.Results.StabilizerBarrier.Failure

/-!
# Products of local sign tests stay in the block span
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Frame

variable (F : Frame Ω l) (B : Submodule Bit (Label l))

def algebra : Submodule ℂ (Op Ω) := Submodule.span ℂ (F.W '' (B : Set (Label l)))

theorem algebra_word {p : Label l} (hp : p ∈ B) : F.W p ∈ F.algebra B :=
  Submodule.subset_span (Set.mem_image_of_mem F.W hp)

theorem algebra_one : (1 : Op Ω) ∈ F.algebra B :=
  F.identity ▸ F.algebra_word B B.zero_mem

theorem algebra_right {A : Op Ω} (ha : A ∈ F.algebra B) {p : Label l} (hp : p ∈ B) :
    A * F.W p ∈ F.algebra B := by
  unfold algebra at ha
  induction ha using Submodule.span_induction with
  | mem A h =>
    obtain ⟨a,hb,rfl⟩ := h
    obtain ⟨z,hz,he⟩ := F.combine a p
    have e : F.W a * F.W p = z⁻¹ • F.W (a+p) := by rw [he,inv_smul_smul₀ hz]
    rw [e]
    exact (F.algebra B).smul_mem _ (F.algebra_word B (B.add_mem hb hp))
  | zero => rw [zero_mul]; exact (F.algebra B).zero_mem
  | add A D _ _ hi hj =>
    rw [add_mul]
    exact (F.algebra B).add_mem hi hj
  | smul c A _ hi =>
    rw [smul_mul_assoc]
    exact (F.algebra B).smul_mem c hi

theorem algebra_pass {A : Op Ω} (ha : A ∈ F.algebra B) (v : Vec Ω)
    {p : Label l} (hp : p ∈ B) : A * (1 - F.failTest v p) ∈ F.algebra B := by
  have he : A * F.signed v p ∈ F.algebra B := by
    rcases F.signed_cases v p with h|h
    · rw [h]; exact F.algebra_right B ha hp
    · rw [h,mul_neg]; exact (F.algebra B).neg_mem (F.algebra_right B ha hp)
  rw [failTest,mul_sub,mul_one,mul_smul_comm,mul_sub,mul_one]
  exact (F.algebra B).sub_mem ha ((F.algebra B).smul_mem _ ((F.algebra B).sub_mem ha he))

end Frame

end TruthMines.Results.StabilizerBarrier
