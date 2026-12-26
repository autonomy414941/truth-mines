module

public import TruthMines.Results.SignedBall.Blocks
public import TruthMines.Results.SignedBall.Product

/-!
# Transferring a relative witness to a fan

Sum the charges over the whole ambient space. Every nonzero term
already belongs to the fan. On an interval of a fan facet, choose one
component that can go outside D. In all other components every
observation belongs to D. Thus the charge is the original weight in
the chosen component, possibly increased to M.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open Finset AmpleObstruction

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

noncomputable def rel (A D : Family X) (w : Pair X → ℝ) (q : Pair X) :=
  hit (family A) q * w q - hit (family D) q * w q

noncomputable def weight (A D : Family X) (M : ℝ) (w : Pair X → ℝ)
    (q : Pair (I × X)) := charge M (hit (family D)) (rel A D w) (splitPair q)

variable {A D : Family X} {M : ℝ} {w : Pair X → ℝ}

theorem hit_row {C : Family X} {x : Finset X} (hx : mask x ∈ C) (t : Finset X) :
    hit (family C) (t,t ∩ x) = 1 := by
  have hm : t ∩ x ∈ traces (family C) t := mem_image_of_mem _ (mem_family.mpr hx)
  simp [hit, hm]

private theorem reaches {C : Family X} {q : Pair X} (h : hit (family C) q ≠ 0) :
    q.2 ∈ traces (family C) q.1 := by
  by_contra hn
  exact h (by simp [hit, hn])

private theorem reaches_rel (hsub : D ⊆ A) {q : Pair X} (h : rel A D w q ≠ 0) :
    q.2 ∈ traces (family A) q.1 := by
  by_contra hn
  have hd : q.2 ∉ traces (family D) q.1 := fun hm =>
    hn (traces_mono (fun _ hz => mem_family.mpr (hsub (mem_family.mp hz))) q.1 hm)
  exact h (by simp [rel, hit, hn, hd])

theorem total_weight [Nonempty I] (hsub : D ⊆ A) (M : ℝ) (w : Pair X → ℝ) :
    score (hit (family (fan I A D))) (weight A D M w) =
      ∑ y : I → Pair X, charge M (hit (family D)) (rel A D w) y := by
  apply Fintype.sum_equiv splitPair
  intro q
  by_cases hm : q.2 ∈ traces (family (fan I A D)) q.1
  · simp [hit, hm, weight]
  let y := splitPair q
  have vanish (i : I) (hi : (y i).2 ∈ traces (family A) (y i).1) :
      ∏ j ∈ univ.erase i, hit (family D) (y j) = 0 := by
    by_contra hn
    apply hm (assemble hsub q i hi _)
    intro j hj
    exact reaches (fun h => hn (prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) h))
  have base_zero : ∏ j, hit (family D) (y j) = 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [← mul_prod_erase _ _ (mem_univ i)]
    by_cases h : hit (family D) (y i) = 0
    · rw [h, zero_mul]
    rw [vanish i (traces_mono (fun _ hz => mem_family.mpr (hsub (mem_family.mp hz))) _
      (reaches h)), mul_zero]
  have sum_zero : ∑ i, rel A D w (y i) * ∏ j ∈ univ.erase i, hit (family D) (y j) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : rel A D w (y i) = 0
    · rw [hi, zero_mul]
    rw [vanish i (reaches_rel hsub hi), mul_zero]
  change hit _ q * _ = charge M _ _ y
  rw [charge, base_zero, sum_zero, mul_zero, add_zero]
  simp [hit, hm]

theorem dominates (hM : ∀ q, w q ≤ M)
    {x : Finset (I × X)} (hx : mask x ∈ fan I A D) (i : I)
    (hi : ∀ j, j ≠ i → rowAt (mask x) j ∈ D) (t : Finset (I × X)) :
    w (blocks t i, blocks t i ∩ blocks x i) ≤ weight A D M w (t,t ∩ x) := by
  let y := splitPair (t, t ∩ x)
  have hy (j) : y j = (blocks t j, blocks t j ∩ blocks x j) := by simp [y]
  have large_hit (j) : hit (family A) (y j) = 1 := by
    rw [hy]
    exact hit_row (by rw [block_mask]; exact hx.1 j) _
  have small_hit (j) (hj : j ≠ i) : hit (family D) (y j) = 1 := by
    rw [hy]
    exact hit_row (by rw [block_mask]; exact hi j hj) _
  have hz (j) (hj : j ≠ i) : rel A D w (y j) = 0 := by
    simp [rel, large_hit, small_hit j hj]
  rw [← hy, weight, charge_at M small_hit hz, rel, large_hit, one_mul]
  have he : hit (family D) (y i) = 1 ∨ hit (family D) (y i) = 0 := by
    unfold hit
    split <;> simp
  rcases he with he | he <;> simp [he, hM]

theorem interval_weight [Nonempty I] (hM : ∀ q, w q ≤ M)
    (hw : ∀ s x, 0 ≤ ∑ t with s ⊆ t, w (t, t ∩ x))
    (s x : Finset (I × X)) (hx : x ∈ family (fan I A D)) :
    0 ≤ ∑ t with s ⊆ t, weight A D M w (t, t ∩ x) := by
  have hx' := mem_family.mp hx
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≠ i → rowAt (mask x) j ∈ D := by
    by_cases hh : ∃ i, rowAt (mask x) i ∉ D
    · obtain ⟨i,hi⟩ := hh
      exact ⟨i, fun j hj => by_contra fun hn => hj (hx'.2 j i hn hi)⟩
    exact ⟨Classical.arbitrary I, fun j _ => by_contra fun hn => hh ⟨j, hn⟩⟩
  refine le_trans ?_ (sum_le_sum fun t _ => dominates hM hx' i hi t)
  rw [above_sum s (fun v => w (v i, v i ∩ blocks x i)), sum_line i _ (fun t => w (t,t ∩ blocks x i))]
  apply mul_nonneg (hw _ _)
  rw [← Nat.cast_prod]
  exact Nat.cast_nonneg _

end TruthMines.Results.SignedBall
