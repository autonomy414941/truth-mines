module

public import TruthMines.Results.FilteredCauchy.Statement
import TruthMines.Results.FilteredCauchy.Triangular

/-! Solving the triangular change of variables starting at the last slot. -/

@[expose] public section

namespace TruthMines.Results.FilteredCauchy

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ} {x y w : ℕ → K}


def changeMap (n : ℕ) (x y w : ℕ → K) : (ℕ → V) →ₗ[K] (ℕ → V) where
  toFun := transform n x y w
  map_add' := by
    intro v u
    funext i
    by_cases hi : i < n
    · simp only [Pi.add_apply, transform, ite_eq_left hi, smul_add, sum_add_distrib]
    · simp [transform, hi]
  map_smul' := by
    intro c v
    funext i
    change transform n x y w (c • v) i = c • transform n x y w v i
    by_cases hi : i < n
    · simp only [transform, ite_eq_left hi, Pi.smul_apply, smul_sum]
      exact sum_congr rfl fun j _ => smul_comm _ _ _
    · simp [transform, hi]

theorem change_injective (h : Data n x y w) :
    Function.Injective (changeMap (V := V) n x y w) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  change transform n x y w v = 0 at hv
  have ht := (flag_iff h (fun _ => (⊥ : Submodule K V)) antitone_const v).mpr
    (fun i _ => by simp [hv])
  funext i
  by_cases hi : i < n
  · exact (Submodule.mem_bot K).mp (ht i hi)
  · simpa [transform, hi] using congrFun hv i

theorem solve_slot (h : Data n x y w) (v : ℕ → V) (i : ℕ) (hi : i < n) (u : V) :
    ∃ v' : ℕ → V, transform n x y w v' i = u ∧ (∀ j, i < j → v' j = v j) := by
  let r := ∑ j ∈ (range n).erase i, coeff x y w i i j • v j
  let a := (coeff x y w i i i)⁻¹ • (u-r)
  refine ⟨Function.update v i a, ?_, fun j hj => Function.update_of_ne hj.ne' a v⟩
  have he : (∑ j ∈ (range n).erase i, coeff x y w i i j • Function.update v i a j) = r :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [transform_apply _ i hi, he, Function.update_self]
  exact (congrArg (· + r) (smul_inv_smul₀ (diagonal h i hi) (u-r))).trans (sub_add_cancel u r)

theorem solve_tail (h : Data n x y w) (u : ℕ → V) (i : ℕ) (hi : i ≤ n) :
    ∃ v, ∀ j, i ≤ j → transform n x y w v j = u j := by
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨u, fun j hj => ?_⟩
    simp [transform, not_lt.mpr hj]
  | of_succ i hi ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨v', hv', he⟩ := solve_slot h v i hi (u i)
    refine ⟨v', ?_⟩
    intro j hj
    rcases eq_or_lt_of_le hj with hij | hij
    · subst j
      exact hv'
    · exact (same_after v' v j fun k hk => he k (hij.trans_le hk)).trans (hv j hij)

theorem change_bijective (h : Data n x y w) :
    Function.Bijective (changeMap (V := V) n x y w) := by
  refine ⟨change_injective h, fun u => ?_⟩
  obtain ⟨v, hv⟩ := solve_tail h u 0 (Nat.zero_le n)
  exact ⟨v, funext fun i => hv i (Nat.zero_le i)⟩

end TruthMines.Results.FilteredCauchy
