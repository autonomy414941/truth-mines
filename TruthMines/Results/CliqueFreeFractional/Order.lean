module

public import TruthMines.Core.Combinatorics.GraphDegeneracy
public import TruthMines.Results.CliqueFreeFractional.Sampling

/-!
# Counting edges and triangles by their last vertex
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

export TruthMines.Core.Combinatorics (Strict back Bound mem_back back_mono)

namespace Strict
export TruthMines.Core.Combinatorics.Strict (restrict)
end Strict

namespace Bound
export TruthMines.Core.Combinatorics.Bound (restrict)
end Bound

variable {V : Type*}
variable {G : SimpleGraph V} {S T : Finset V} {x y z : V} {r : ℕ}
variable {f : V → ℕ}

def Avoids (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Prop :=
  ∀ T ⊆ S, ¬ G.IsNClique r T

def degree (G : SimpleGraph V) (f : V → ℕ) (S : Finset V) (y : V) : ℝ :=
  #(back G f S y)

def common (G : SimpleGraph V) (f : V → ℕ) (S : Finset V) (x y : V) : ℝ :=
  #(back G f S x ∩ back G f S y)

/-- Every triangle with y last has a unique middle vertex x. -/
def triangles (G : SimpleGraph V) (f : V → ℕ) (S : Finset V) (y : V) : ℝ :=
  ∑ x ∈ back G f S y, common G f S x y

theorem Avoids.restrict (h : Avoids G S r) (s : T ⊆ S) : Avoids G T r :=
  fun _ hu => h _ (hu.trans s)

theorem degree_mono (G : SimpleGraph V) (f : V → ℕ) (s : T ⊆ S) (y : V) :
    degree G f T y ≤ degree G f S y :=
  Nat.cast_le.mpr (card_le_card (back_mono G f s y))

theorem triangles_nn (G : SimpleGraph V) (f : V → ℕ) (S : Finset V) (y : V) :
    0 ≤ triangles G f S y :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem triangles_mono (G : SimpleGraph V) (f : V → ℕ) (s : T ⊆ S) (y : V) :
    triangles G f T y ≤ triangles G f S y := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun x => common G f S x y)
    (back_mono G f s y) (fun _ _ _ => Nat.cast_nonneg _))
  exact sum_le_sum fun x _ => Nat.cast_le.mpr (card_le_card
    (inter_subset_inter (back_mono G f s x) (back_mono G f s y)))

theorem triangle_present (hx : x ∈ back G f S y) (hz : z ∈ back G f S x ∩ back G f S y) :
    1 ≤ triangles G f S y := by
  have pos := card_pos.mpr (show (back G f S x ∩ back G f S y).Nonempty from ⟨z, hz⟩)
  have he : 1 ≤ common G f S x y := by unfold common; exact_mod_cast pos
  exact he.trans (single_le_sum (f := fun x => common G f S x y)
    (fun _ _ => Nat.cast_nonneg _) hx)

theorem back_weight (G : SimpleGraph V) (f : V → ℕ) (s : T ⊆ S) (y : V) :
    degree G f T y = ∑ x ∈ back G f S y, hit x T := by
  have he : (back G f S y).filter (· ∈ T) = back G f T y := by
    ext x
    simp only [mem_filter, mem_back]
    grind
  unfold degree hit
  rw [sum_boole, he]

theorem triangle_weight (G : SimpleGraph V) (f : V → ℕ) (s : T ⊆ S) (y : V) :
    triangles G f T y = ∑ x ∈ back G f S y,
      ∑ z ∈ back G f S x ∩ back G f S y, hit x T * hit z T := by
  have he : (back G f S y).filter (· ∈ T) = back G f T y := by
    ext x
    simp only [mem_filter, mem_back]
    grind
  unfold triangles
  rw [← he, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have eq : (back G f S x ∩ back G f S y).filter (· ∈ T) =
      back G f T x ∩ back G f T y := by
    ext z
    simp only [mem_filter, mem_inter, mem_back]
    grind
  by_cases hx : x ∈ T
  · simp only [hx, ite_true, hit, one_mul, sum_boole, eq, common]
  simp [hit, hx]

end TruthMines.Results.CliqueFreeFractional
