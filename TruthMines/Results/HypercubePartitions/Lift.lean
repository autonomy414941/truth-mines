module

public import Mathlib.InformationTheory.Hamming
public import TruthMines.Results.HypercubePartitions.Templates
public import TruthMines.Results.HypercubePartitions.Blocks

/-!
# Lifting exact-weight templates to partitions

Each block contributes its parity times the template column and the
moments of a flexible label. A single bit flip changes the binary
component by the column and the moments by an arbitrary multiple
of the block's Vandermonde row. The characteristics can differ.
-/

@[expose] public section

namespace TruthMines.Results.HypercubePartitions

open Finset Green40Research

variable {W I J G : Type} [Fintype W] [DecidableEq W] [AddCommGroup G]

private theorem toggle_dist (x y : Bits W) (w : W) (hw : y w = x w) :
    hammingDist x (toggle y w) = hammingDist x y + 1 := by
  have he : (univ.filter fun k => x k ≠ toggle y w k) = insert w (univ.filter fun k => x k ≠ y k) := by
    ext k
    simp only [mem_insert, mem_filter, mem_univ, true_and]
    by_cases h : k = w
    · simp [h, toggle, hw]
    · simp [h, toggle]
  rw [hammingDist, he, card_insert_of_notMem (by simp [hw])]
  rfl

/-- Realize one prescribed increment in each selected block. The
unselected blocks are kept intact in the induction. -/
private theorem apply_changes {r : ℕ} (e : J × I ↪ W) (c : Bits W → G)
    (pos : Fin r → J) (inj : Function.Injective pos) (v : Fin r → G)
    (step : ∀ x j, ∃ i, c (toggle x (e (pos j,i))) = c x + v j)
    (x : Bits W) (S : Finset (Fin r)) :
    ∃ y, hammingDist x y = S.card ∧ c y = c x + ∑ j ∈ S, v j ∧
      ∀ k ∉ S, ∀ i, y (e (pos k,i)) = x (e (pos k,i)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x, by simp, by simp, fun _ _ _ => rfl⟩
  | @insert j S hj ih =>
    obtain ⟨y, hd, hc, rest⟩ := ih
    obtain ⟨i, hi⟩ := step y j
    refine ⟨toggle y (e (pos j,i)), ?_, ?_, ?_⟩
    · rw [toggle_dist _ _ _ (rest j hj i), hd, card_insert_of_notMem hj]
    · rw [hi, hc, sum_insert hj, add_assoc, add_comm _ (v j)]
    · intro k hk t
      obtain ⟨ne, out⟩ := not_or.mp (mt mem_insert.mpr hk)
      simp [toggle, inj.ne ne, rest k out t]

variable {r d s n : ℕ}

private theorem moment_coloring {F : Type} [Field F] [Fintype I] [DecidableEq I]
    (e : Fin d × I ↪ Fin n) (tag : Fin d → Bits (Fin s))
    (cover : ExactCover r tag) (addr : Fin d ↪ F) (flex : Flexible I F) :
    ∃ c : Bits (Fin n) → Bits (Fin s) × (Fin r → F),
      ∀ x z, ∃ y, hammingDist x y = r ∧ c y = z := by
  obtain ⟨g, hg⟩ := flex
  let f (j : Fin d) (y : Bits I) : Bits (Fin s) × (Fin r → F) :=
    (binarySum (fun _ => tag j) y, fun k => g y * addr j ^ k.val)
  let c := blockSum e f
  refine ⟨c, fun x z => ?_⟩
  obtain ⟨pick, hp⟩ := cover (z - c x).1
  obtain ⟨p, inj, eq⟩ := lifted_hit tag addr addr.injective pick hp (z - c x).2
  let v (j : Fin r) := liftColumn r tag addr (p j)
  have change : ∀ u j, ∃ i, c (toggle u (e ((p j).1,i))) = c u + v j := by
    intro u j
    let y : Bits I := fun i => u (e ((p j).1,i))
    obtain ⟨i, hi⟩ := hg y (g y + (p j).2)
    refine ⟨i, blockSum_change e f u (p j).1 i (v j) ?_⟩
    change f (p j).1 (toggle y i) = f (p j).1 y + v j
    apply Prod.ext
    · exact binarySum_toggle (fun _ => tag (p j).1) y i
    · funext k
      change g (toggle y i) * _ = g y * _ + (p j).2 * _
      rw [hi, add_mul]
  obtain ⟨y, hd, hc, _⟩ := apply_changes e c _ inj v change x univ
  refine ⟨y, by simpa using hd, ?_⟩
  have he : ∑ j, v j = z - c x := eq
  rw [hc, he, add_sub_cancel]

/-- A template with d positions can be expanded inside any n-bit word
using d disjoint blocks and an arbitrary prime interpolation alphabet. -/
theorem finite_partition {p k l q : ℕ} {tag : Fin d → Bits (Fin s)}
    (cover : ExactCover r tag) (hp : p.Prime) (hl : 0 < l) (h : p*l ≤ 2^k)
    (hq : q.Prime) (lower : d ≤ q) (upper : q ≤ p^2*l)
    (room : d*((p+1)*2^k) ≤ n) :
    ∃ color : Bits (Fin n) → Fin (2^s * q^r),
      ∀ x z, ∃ y, hammingDist x y = r ∧ color y = z := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨I, fint, dec, size, flex⟩ :=
    flexible_block (A := ZMod q) hp hl h (by simpa [ZMod.card] using upper)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d × I) ≤ Fintype.card (Fin n) by simpa [size] using room)
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card (ZMod q) by simpa [ZMod.card] using lower)
  obtain ⟨c, hc⟩ := moment_coloring e tag cover a flex
  let b : (Bits (Fin s) × (Fin r → ZMod q)) ≃ Fin (2^s * q^r) :=
    Fintype.equivFinOfCardEq (by simp [Bits, ZMod.card])
  refine ⟨b ∘ c, fun x z => ?_⟩
  obtain ⟨y, hy, hz⟩ := hc x (b.symm z)
  exact ⟨y, hy, by rw [Function.comp_apply, hz, b.apply_symm_apply]⟩

end TruthMines.Results.HypercubePartitions
