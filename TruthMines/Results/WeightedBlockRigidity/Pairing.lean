module

public import TruthMines.Results.WeightedBlockRigidity.Statement

/-! Consequences of equality of the weighted Gram rows. -/

public section

namespace TruthMines.Results.WeightedBlockRigidity

open Finset

variable {K ι β : Type*} [Field K] [StarRing K]

variable {c : ι → K} {L : Submodule K (ι → K)} {p : ι → β} {i j : ι}

theorem gram_ne (hc : c i ≠ 0) {x : ι → K} (h : x i ≠ 0) :
    gram c x x i ≠ 0 :=
  mul_ne_zero (mul_ne_zero hc (star_ne_zero.mpr h)) h

theorem gram_eq (h : row c L i = row c L j) (x y : L) :
    gram c x.val y.val i = gram c x.val y.val j :=
  congrFun (congrFun h x) y

theorem active_at (hc : c i ≠ 0) (h : row c L i = row c L j)
    (x : L) (hi : x.val i ≠ 0) : x.val j ≠ 0 := by
  intro e
  apply gram_ne hc hi
  rw [gram_eq h x x]
  simp [gram, e]

theorem gram_ratio (c : ι → K) (w x : ι → K) (hi : w i ≠ 0) :
    gram c w w i * (x i / w i) = gram c w x i := by
  unfold gram
  rw [mul_assoc, mul_comm (w i), div_mul_cancel₀ _ hi]

theorem block_ratio (hc : c i ≠ 0) (h : row c L i = row c L j)
    (w x : L) (hi : w.val i ≠ 0) :
    x.val i / w.val i = x.val j / w.val j := by
  have hj := active_at hc h w hi
  apply mul_left_cancel₀ (gram_ne hc hi)
  rw [gram_ratio c w.val x.val hi, gram_eq h w x, gram_eq h w w, gram_ratio c w.val x.val hj]

theorem multiplier_block (hc : ∀ k, c k ≠ 0) (ha : Active L)
    (u : ι → K) (hu : Preserves L u) : Blockwise (row c L) u := by
  intro i j h
  obtain ⟨w, hi⟩ := ha i
  have hj := active_at (hc i) h w hi
  let y : L := ⟨fun k => u k * w.val k, hu w⟩
  have e := block_ratio (hc i) h w y hi
  change u i * w.val i / w.val i = u j * w.val j / w.val j at e
  rwa [mul_div_cancel_right₀ _ hi, mul_div_cancel_right₀ _ hj] at e

theorem generate (hc : ∀ k, c k ≠ 0) (he : Compatible c L p) (hs : Stable L p)
    (w : L) (hw : ∀ k, w.val k ≠ 0) : GeneratedBy L p w.val := by
  intro x
  constructor
  · intro hx
    exact ⟨fun i => x i / w.val i,
      fun i j hij => block_ratio (hc i) (he i j hij) w ⟨x, hx⟩ (hw i),
      fun i => (div_mul_cancel₀ _ (hw i)).symm⟩
  · rintro ⟨u, hu, e⟩
    rw [funext e]
    exact hs u hu w

theorem triple_of_generated {w : L} (hg : GeneratedBy L (row c L) w.val) :
    Triple c L := by
  intro x y z
  obtain ⟨u, hu, e⟩ := (hg z.val).mp z.property
  refine (hg _).mpr ⟨fun i => gram c x.val y.val i * u i, ?_, ?_⟩
  · intro i j h
    exact congrArg₂ (· * ·) (gram_eq h x y) (hu i j h)
  · intro i
    rw [e i, mul_assoc]

end TruthMines.Results.WeightedBlockRigidity
