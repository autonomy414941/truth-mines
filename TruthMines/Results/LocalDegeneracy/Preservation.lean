module

public import TruthMines.Results.LocalDegeneracy.Shearer

/-!
# A clique change preserving all the strict inequalities
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

namespace Zone

variable {Z : Zone V} {p q : V → ℚ} {C : V → Prop}

def Together (Z : Zone V) (C : V → Prop) : Prop :=
  ∀ ⦃x y⦄, C x → C y → y ∈ Z.near x

theorem Together.fixed (h : Z.Together C) (eq : ∀ x, ¬C x → q x = p x)
    (S : Finset V) {x : V} (hx : C x) :
    Z.poly q (S \ Z.near x) = Z.poly p (S \ Z.near x) :=
  Z.same p _ fun y hy => eq y (fun he => (mem_sdiff.mp hy).2 (h hx he))

variable [Fintype V]

/-- If a ratio is minimal and nonpositive, one can add any other vertex without
increasing it. This would give a nonpositive ratio on the full vertex set. -/
theorem preserve (good : Z.Safe p) (old : ∀ x, 0 ≤ p x) (new : ∀ x, 0 ≤ q x)
    (together : Z.Together C) (fixed : ∀ x, ¬C x → q x = p x)
    (pos : 0 < Z.poly q univ) : Z.Safe q := by
  let f (S : Finset V) := Z.poly q S / Z.poly p S
  obtain ⟨W, _, least⟩ := univ.powerset.exists_min_image f
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  let r := f W
  have min (S : Finset V) : r * Z.poly p S ≤ Z.poly q S :=
    (le_div_iff₀ (good S)).mp (least S (mem_powerset.mpr (subset_univ _)))
  suffices 0 < r from fun S => (mul_pos this (good S)).trans_le (min S)
  by_contra! hr
  have all (T : Finset V) (sub : W ⊆ T) : Z.poly q T ≤ r * Z.poly p T := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases h : T ⊆ W
      · rw [Subset.antisymm h sub]
        exact ((div_mul_cancel₀ _ (good W).ne').symm : Z.poly q W = r * Z.poly p W).le
      obtain ⟨x, hx⟩ := sdiff_nonempty.mpr h
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
      have le := ih _ (erase_ssubset hx) (subset_erase.mpr ⟨sub, hn⟩)
      let U := T.erase x \ Z.near x
      have extra : r * (p x * Z.poly p U) ≤ q x * Z.poly q U := by
        by_cases hc : C x
        · rw [show Z.poly q U = Z.poly p U from together.fixed fixed _ hc]
          exact (mul_nonpos_of_nonpos_of_nonneg hr
            (mul_nonneg (old x) (good U).le)).trans (mul_nonneg (new x) (good U).le)
        · rw [fixed x hc, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (min U) (old x)
      have del (a) : Z.poly a T = Z.poly a (T.erase x) - a x * Z.poly a U := by
        simpa only [U, insert_erase hx] using Z.deletion a _ (notMem_erase x T)
      rw [del q, del p, mul_sub]
      exact sub_le_sub le extra
  exact pos.not_ge ((all univ (subset_univ _)).trans
    (mul_nonpos_of_nonpos_of_nonneg hr (good univ).le))

end Zone

end TruthMines.Results.LocalDegeneracy
