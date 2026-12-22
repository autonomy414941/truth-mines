-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Propagation

/-!
# Changes in acceptance probability under randomized queries

On each random tape the reference has one fixed transcript. The
average over tapes controls all row choices in aggregate.
-/

@[expose] public section

namespace TruthMines.BooleanOracle
open Finset
open scoped BigOperators
noncomputable section

variable {I U Ω : Type} [Fintype I] [Fintype Ω] [Nonempty Ω]

def accepts (f : Ω → (U → Bool) → Bool) (u : U → Bool) : ℝ :=
  𝔼 a, yes (f a u)

theorem Close.accepts_mass {B : ℝ} {b : U → Bool} {v : I → U → Bool}
    {M : ℕ} {f : Ω → (U → Bool) → Bool} (h : Close b v B) (hb : 0 ≤ B)
    (hf : ∀ a, FullQuery M (f a)) :
    ∑ i, |accepts f (v i) - accepts f b| ≤ M * B := by
  have he (a c : Bool) : |yes a - yes c| = miss c a := by
    cases a <;> cases c <;> norm_num [miss]
  calc
    _ ≤ ∑ i, 𝔼 a, miss (f a b) (f a (v i)) := by
      apply sum_le_sum
      intro i _
      unfold accepts
      rw [← expect_sub_distrib]
      simpa only [he] using abs_expect_le (univ : Finset Ω)
        (fun a ↦ yes (f a (v i)) - yes (f a b))
    _ = 𝔼 a, ∑ i, miss (f a b) (f a (v i)) := by rw [expect_sum_comm]
    _ ≤ _ := by
      have hm := expect_le_expect (s := univ) (fun a _ ↦ (hf a b).mass v hb h)
      simpa only [Fintype.expect_const] using hm

end
end TruthMines.BooleanOracle
