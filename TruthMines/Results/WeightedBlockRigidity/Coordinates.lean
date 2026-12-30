module

public import TruthMines.Results.WeightedBlockRigidity.Statement
import TruthMines.Results.WeightedBlockRigidity.Pairing

/-! Coordinates, dimension and uniform fibers. -/

public section

namespace TruthMines.Results.WeightedBlockRigidity

open Finset

variable {K ι β : Type*} [Field K] [StarRing K]

variable {c : ι → K} {L : Submodule K (ι → K)} {p : ι → β} {r : β → ι}

theorem injective_eval (hc : ∀ i, c i ≠ 0) (he : Compatible c L p)
    (hr : Function.RightInverse r p) :
    Function.Injective (fun (x : L) b => x.val (r b)) := by
  intro x y e
  apply Subtype.ext
  funext i
  by_contra hi
  have h : (x - y).val i ≠ 0 := sub_ne_zero.mpr hi
  apply active_at (hc i) (he i (r (p i)) (hr _).symm) (x - y) h
  exact sub_eq_zero.mpr (congrFun e (p i))

omit [StarRing K] in
theorem surjective_eval [Fintype β] (ha : Active L) (hs : Stable L p)
    (hr : Function.RightInverse r p) :
    Function.Surjective (fun (x : L) b => x.val (r b)) := by
  classical
  intro v
  choose w hw using fun b => ha (r b)
  let u (b : β) (i : ι) := if p i = b then v b / (w b).val (r b) else 0
  have hu (b : β) : Blockwise p (u b) := fun i j h => by simp [u, h]
  let z : ι → K := ∑ b, fun i => u b i * (w b).val i
  have hz : z ∈ L := L.sum_mem fun b _ => hs (u b) (hu b) (w b)
  refine ⟨⟨z, hz⟩, ?_⟩
  funext b
  change z (r b) = v b
  dsimp [z]
  rw [Finset.sum_apply, sum_eq_single b]
  · simpa only [u, hr b, ite_true] using div_mul_cancel₀ (v b) (hw b)
  · intro a _ h
    simp [u, hr b, Ne.symm h]
  · simp

theorem rank_of_blocks [Fintype β] (hc : ∀ i, c i ≠ 0) (ha : Active L)
    (he : Compatible c L p) (hs : Stable L p) (hp : Function.Surjective p) :
    Module.finrank K L = Fintype.card β := by
  let r := Function.surjInv hp
  have hr : Function.RightInverse r p := Function.surjInv_eq hp
  let f : L →ₗ[K] (β → K) :=
    { toFun := fun x b => x.val (r b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f :=
    ⟨injective_eval hc he hr, surjective_eval ha hs hr⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.trans (Module.finrank_pi K)

theorem count_fibers [Fintype ι] [Fintype β] [DecidableEq β] (p : ι → β) (k : ℕ)
    (hk : ∀ b, Fintype.card {i // p i = b} = k) :
    Fintype.card β * k = Fintype.card ι := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p), Fintype.card_sigma]
  simp [hk]

theorem uniform_index [Fintype ι] [Fintype β] [DecidableEq β] (k : ℕ)
    (hc : ∀ i, c i ≠ 0) (hp : Function.Surjective p)
    (hk : ∀ b, Fintype.card {i // p i = b} = k)
    (ht : ∀ i j, (∃ x : L, x.val i ≠ 0) → ∃ y : L, y.val j ≠ 0)
    (he : Compatible c L p) (hs : Stable L p) (hL : L ≠ ⊥) :
    Module.finrank K L = Fintype.card β ∧ Module.finrank K L * k = Fintype.card ι ∧
      (L = ⊤ ↔ k = 1) := by
  obtain ⟨x, hx, h⟩ := L.ne_bot_iff.mp hL
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have ha : Active L := fun j => ht i j ⟨⟨x, hx⟩, hi⟩
  have hdim := rank_of_blocks hc ha he hs hp
  have hmul : Module.finrank K L * k = Fintype.card ι := by
    rw [hdim]
    exact count_fibers p k hk
  refine ⟨hdim, hmul, ?_, ?_⟩
  · intro htop
    have hpos : 0 < Module.finrank K L := by
      have : Nonempty β := ⟨p i⟩
      rw [hdim]
      exact Fintype.card_pos
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [hmul, Nat.mul_one, htop, finrank_top, Module.finrank_pi]
  · intro h1
    apply Submodule.eq_top_of_finrank_eq
    rwa [h1, Nat.mul_one, ← Module.finrank_pi K] at hmul

end TruthMines.Results.WeightedBlockRigidity
