module

public import TruthMines.Results.ErasureGap.Tangent

/-!
# Sharp control of the mass outside the largest two entries
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

variable {x y t : ℝ}

/-- The minimum over triples with a prescribed smallest atom t
occurs when the other two are equal. -/
theorem triple_tail (ht : 0 ≤ t) (hx : t ≤ x) (hy : t ≤ y) (hs : x+y+t = 1) :
    t ≤ 12*(deviation x + deviation y + deviation t) := by
  have he : 0 ≤ 1 - 3*t := by linarith
  have h : 0 ≤ (1-3*t)*(t*(2-3*t)+3*(x-y)^2) := by
    have := show 0 ≤ 2-3*t by linarith
    positivity
  rw [show y = 1-x-t by linarith] at h ⊢
  unfold deviation
  linarith

/-- If the tail exceeds the second atom, bound every remaining
entry by that atom. -/
theorem split_tail (hy : 0 ≤ y) (hx : y ≤ x) (ht : y ≤ t) (hs : x+y+t = 1) :
    t ≤ 12*(deviation x + deviation y + t*(1/2-y)^2) := by
  have he : t = 1-x-y := by linarith
  subst t
  rcases le_total x (1/3) with h|h
  · have hm : 1 ≤ 12*(1-x)*(1-x-y) := by
      nlinarith [mul_le_mul (show 2/3 ≤ 1-x by linarith) (show 1/3 ≤ 1-x-y by linarith)
        (by norm_num) (by linarith)]
    have hi := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hm)
    have hj := mul_nonneg (show 0 ≤ 1-2*x by linarith) (show 0 ≤ 2-6*x by linarith)
    unfold deviation
    linarith
  by_cases hu : y ≤ 1/5
  · have hh : 1 ≤ 12*(1/2-y)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hh (hy.trans ht)
    linarith [deviation_nonneg hy, deviation_nonneg (hy.trans hx)]
  have hm : 1 ≤ 12*(1-x)*(1-(1-x)/2-y) := by
    nlinarith [mul_le_mul (show 2/5 ≤ 1-x by linarith)
      (show 1/3 ≤ 1-(1-x)/2-y by linarith) (by norm_num) (by linarith)]
  have hi := mul_nonneg (show 0 ≤ (1-x)/2-y by linarith) (sub_nonneg.mpr hm)
  have hj := triple_tail (show 0 ≤ (1-x)/2 by linarith)
    (show (1-x)/2 ≤ x by linarith) le_rfl (by ring)
  unfold deviation at *
  linarith

theorem tail_ineq (hy : 0 ≤ y) (hx : y ≤ x) (ht : 0 ≤ t) (hs : x+y+t = 1) :
    t ≤ 12*(deviation x + deviation y + t*(1/2-min y t)^2) := by
  rcases le_total y t with h|h
  · rw [min_eq_left h]
    exact split_tail hy hx h hs
  rw [min_eq_right h,show (1/2-t)^2 = (t-1/2)^2 by ring]
  exact triple_tail ht (h.trans hx) h hs

variable {C : Type} [Fintype C] [Nontrivial C] {p : C → ℝ}

/-- The factor 12 is attained by the uniform law on three atoms. -/
theorem largest_two (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) :
    ∃ i j, i ≠ j ∧ 1-p i-p j ≤ 12 * loss p := by
  obtain ⟨i,hi,hx⟩ := univ.exists_max_image p univ_nonempty
  obtain ⟨l,hl⟩ := exists_ne i
  obtain ⟨j,hj,hy⟩ := (univ.erase i).exists_max_image p
    ⟨l,mem_erase.mpr ⟨hl,mem_univ _⟩⟩
  let T := (univ.erase i).erase j
  let d := 1 - ∑ k, p k
  let t := 1 - p i - p j
  have hd : 0 ≤ d := sub_nonneg.mpr hs
  have he : t = d + ∑ k ∈ T, p k := by
    unfold t d
    rw [before_merge (fun u ↦ u) p hi hj]
    change 1-p i-p j = 1-(p i+p j+∑ k ∈ T, p k) + ∑ k ∈ T, p k
    ring
  have ht : 0 ≤ t := he.symm ▸ add_nonneg hd (sum_nonneg fun k _ ↦ hp k)
  have hu : p i + p j + t = 1 := by unfold t; ring
  have hij := hx j (mem_univ j)
  let m := min (p j) t
  have hm : 0 ≤ m := le_min (hp j) ht
  have mh : m ≤ 1/2 := (min_le_left _ _).trans (show p j ≤ 1/2 by linarith)
  have hl (k) (hk : k ∈ T) : p k ≤ m := by
    refine le_min (hy k (mem_erase.mp hk).2) ?_
    rw [he]
    exact (single_le_sum (fun a _ ↦ hp a) hk).trans (le_add_of_nonneg_left hd)
  have hb : t*(1/2-m)^2 ≤ d/4 + ∑ k ∈ T, deviation (p k) := by
    rw [he,add_mul,sum_mul]
    refine add_le_add ?_ (sum_le_sum ?_)
    · rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hd
    intro k hk
    unfold deviation
    exact mul_le_mul_of_nonneg_left (by nlinarith [hl k hk]) (hp _)
  have hh := tail_ineq (hp j) hij ht hu
  refine ⟨i,j,(mem_erase.mp hj).1.symm,?_⟩
  unfold loss
  rw [before_merge deviation p hi hj]
  change t ≤ 12*(d/4+(deviation (p i)+deviation (p j)+∑ k ∈ T, deviation (p k)))
  change t ≤ 12*(deviation (p i)+deviation (p j)+t*(1/2-m)^2) at hh
  linarith

end TruthMines.Results.ErasureGap
