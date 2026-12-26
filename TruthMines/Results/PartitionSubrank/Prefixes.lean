module

public import TruthMines.Results.PartitionSubrank.Ordered
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Linear equations for adjoining one more vector to the ordered list.
Only the entries preceding the last slot of a cut have to be specified. -/

@[expose] public section

open Finset Module
open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.Results.PartitionSubrank
noncomputable section

variable {n k s : ℕ} {ι K A : Type} [Field K] [Fintype ι] [Fintype A]

theorem fresh (v : Fin k → ι → K) (hv : LinearIndependent K v)
    (M : A → ι → K) (hd : Fintype.card A + k < Fintype.card ι) :
    ∃ z, z ∉ Submodule.span K (Set.range v) ∧ ∀ a, ∑ j, M a j * z j = 0 := by
  let L := (Matrix.of M).mulVecLin
  have hn := L.finrank_range_add_finrank_ker
  have hr := L.range.finrank_le
  rw [finrank_pi] at hn hr
  by_contra! h
  have hs : L.ker ≤ Submodule.span K (Set.range v) := by
    intro z hz
    by_contra hz'
    obtain ⟨a,ha⟩ := h z hz'
    exact ha (congrFun (LinearMap.mem_ker.mp hz) a)
  have he := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hv,Fintype.card_fin] at he
  omega

/-- The largest number of j-subsets of s−1 places for 0 ≤ j < n. -/
theorem choices_le (h : k < s) {j : ℕ} (hj : j < n) :
    k.choose j ≤ choices s n := by
  apply (Nat.choose_le_choose j (show k ≤ s-1 by omega)).trans
  unfold choices
  rcases le_total ((s-1)/2) (n-1) with he|he
  · rw [min_eq_right he]
    exact Nat.choose_le_middle _ _
  rw [min_eq_left he]
  suffices hh : ∀ i, j ≤ i → i ≤ (s-1)/2 → (s-1).choose j ≤ (s-1).choose i from
    hh _ (by omega) he
  intro i hi
  induction hi with
  | refl => exact fun _ => le_rfl
  | @step i _ ih =>
    intro h'
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

def prior (i : Fin n) (p : Words i.val k) (j : Fin n) :=
  if h : j.val < i.val then (p.val.orderEmbOfFin p.property ⟨j.val,h⟩).val else 0

theorem prior_exists (i : Fin n) (f : Fin n → ℕ) (hf : StrictMono f) (hi : f i = k) :
    ∃ p : Words i.val k, ∀ j < i, prior i p j = f j := by
  let g (j : Fin i.val) : Fin k := ⟨f ⟨j.val,lt_trans j.isLt i.isLt⟩, by
    rw [← hi]; exact hf (show (⟨j.val,_⟩ : Fin n) < i from j.isLt)⟩
  have hg : StrictMono g := fun a b h => show f _ < f _ from hf h
  let p : Words i.val k := ⟨univ.image g,by
    rw [card_image_of_injective _ hg.injective,card_univ,Fintype.card_fin]⟩
  have he : g = p.val.orderEmbOfFin p.property :=
    orderEmbOfFin_unique _ (fun j => mem_image_of_mem _ (mem_univ j)) hg
  refine ⟨p,fun j hj => ?_⟩
  unfold prior
  rw [dite_eq_left (show j.val < i.val from hj), ← he]

end
end TruthMines.Results.PartitionSubrank
