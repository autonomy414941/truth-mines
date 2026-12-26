module

public import TruthMines.Results.ErasureMAC.Product

/-!
# A sharp moment inequality with a correction for a majority atom
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

def majority (x : ℝ) := if x ≤ 1/2 then 0 else (1-2*x)^2

def surplus (u v w : ℝ) := 1 - 5*u + 4*v + 2*u^2 - w

variable {x y z u : ℝ}

/-- The surplus expressed in terms of second and third power sums
decreases upon merging two entries with combined mass at most one half. -/
theorem merge_surplus (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1/2)
    (hu : u ≤ (1-(x+y))^2) (v w : ℝ) :
    surplus ((x+y)^2+u) ((x+y)^3+v) (majority (x+y)+w) ≤
    surplus (x^2+y^2+u) (x^3+y^3+v) (majority x+majority y+w) := by
  have hh : 0 ≤ 10-12*(x+y)-8*(u+x^2+x*y+y^2) := by
    linarith [mul_nonneg (show 0 ≤ 1-2*(x+y) by linarith)
      (show 0 ≤ 2+8*(x+y) by linarith),mul_nonneg hx hy]
  simp only [surplus,majority,ite_eq_left hs,ite_eq_left (show x ≤ 1/2 by linarith),
    ite_eq_left (show y ≤ 1/2 by linarith)]
  linarith [mul_nonneg (mul_nonneg hx hy) hh]

theorem three_surplus (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (he : x+y+z = 1) :
    0 ≤ surplus (x^2+y^2+z^2) (x^3+y^3+z^3) (majority x+majority y+majority z) := by
  by_cases hz : z ≤ 1/2
  · have hc : 0 ≤ 6*x^2-10*x+3 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-3*x by linarith) (show 0 ≤ 8-6*x by linarith)]
    have hi : 0 ≤ ((z-y)^4+(z-y)^2*(6*x^2-10*x+3)+x^2*(3*x-1)^2)/2 := by positivity
    simp only [surplus,majority,ite_eq_left hz,ite_eq_left (hyz.trans hz),
      ite_eq_left (hxy.trans (hyz.trans hz))]
    refine hi.trans_eq ?_
    rw [show z = 1-x-y by linarith]
    ring
  refine le_trans ?_ (merge_surplus hx (hx.trans hxy) (by linarith)
    (show z^2 ≤ (1-(x+y))^2 by rw [show 1-(x+y) = z by linarith]) (z^3) (majority z))
  simp only [surplus,majority,ite_eq_left (show x+y ≤ 1/2 by linarith),ite_eq_right hz]
  rw [show x+y = 1-z by linarith]
  linarith [sq_nonneg (1-2*z),sq_nonneg ((1-2*z)^2)]

variable {I : Type} {S : Finset I} {p : I → ℝ}

theorem surplus_sum (hp : ∀ i ∈ S, 0 ≤ p i) (hs : ∑ i ∈ S, p i = 1)
    (hS : 3 ≤ S.card) :
    0 ≤ surplus (∑ i ∈ S, p i^2) (∑ i ∈ S, p i^3) (∑ i ∈ S, majority (p i)) := by
  induction n : S.card using Nat.strong_induction_on generalizing S p with
  | h n ih =>
    obtain ⟨i,hi,hx⟩ := S.exists_min_image p (card_pos.mp (by omega))
    have hd := card_erase_of_mem hi
    obtain ⟨j,hj,hy⟩ := (S.erase i).exists_min_image p (card_pos.mp (by omega))
    let T := (S.erase i).erase j
    have ht : T.card = (S.erase i).card-1 := card_erase_of_mem hj
    have hx' := hp i hi
    have hy' := hp j (mem_erase.mp hj).2
    have hxy := hx j (mem_erase.mp hj).2
    have hl (k) (hk : k ∈ T) := hy k (mem_erase.mp hk).2
    have hu : p i+p j+∑ k ∈ T, p k = 1 := (before_merge id p hi hj).symm.trans hs
    rw [before_merge (fun t ↦ t^2) p hi hj,before_merge (fun t ↦ t^3) p hi hj,
      before_merge majority p hi hj]
    change 0 ≤ surplus (p i^2+p j^2+∑ k ∈ T, p k^2) (p i^3+p j^3+∑ k ∈ T, p k^3)
      (majority (p i)+majority (p j)+∑ k ∈ T, majority (p k))
    rcases hS.eq_or_lt with hh|hh
    · obtain ⟨k,hk⟩ := card_eq_one.mp (show T.card = 1 by omega)
      have hyk := hl k (by simp [hk])
      simp only [hk,sum_singleton] at hu ⊢
      exact three_surplus hx' hxy hyk hu
    have hw : (T.card : ℝ)*p j ≤ ∑ k ∈ T, p k := by simpa using sum_le_sum hl
    have hT : (2:ℝ) ≤ T.card := by exact_mod_cast (show 2 ≤ T.card by omega)
    have hc : p i+p j ≤ 1/2 := by nlinarith
    have hz (k) (hk : k ∈ S.erase i) : 0 ≤ combine p i j k := by
      unfold combine
      split
      · exact add_nonneg hx' hy'
      exact hp k (mem_erase.mp hk).2
    have h := ih (S.erase i).card (by omega) hz ((after_merge id p hj).trans hu) (by omega) rfl
    rw [after_merge (fun t ↦ t^2) p hj,after_merge (fun t ↦ t^3) p hj,
      after_merge majority p hj] at h
    have ht2 := powers_le T p (fun k hk ↦ hy'.trans (hl k hk)) (show (2:ℕ) ≠ 0 by decide)
    rw [show ∑ k ∈ T, p k = 1-(p i+p j) by linarith] at ht2
    exact h.trans (merge_surplus hx' hy' hc ht2 _ _)

/-- Completing a subprobability by three equal masses can only
decrease the surplus. -/
theorem surplus_sub [Fintype I] (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) :
    0 ≤ surplus (∑ i, p i^2) (∑ i, p i^3) (∑ i, majority (p i)) := by
  let d := 1-∑ i, p i
  have hd : 0 ≤ d := sub_nonneg.mpr hs
  have hu : d ≤ 1 := sub_le_self _ (sum_nonneg fun i _ ↦ hp i)
  let w : I ⊕ Fin 3 → ℝ := Sum.elim p (fun _ ↦ d/3)
  have hw (i) (_hi : i ∈ univ) : 0 ≤ w i := by
    cases i
    · exact hp _
    exact div_nonneg hd (by norm_num)
  have ht : ∑ i, w i = 1 := by
    simp [w,d,Fintype.sum_sum_type]
    ring
  have hh := surplus_sum hw ht (by simp)
  have hz : majority (d/3) = 0 := ite_eq_left (by linarith : d/3 ≤ 1/2)
  simp [w,Fintype.sum_sum_type,hz] at hh
  have h2 := powers_le univ p (fun i _ ↦ hp i) (show (2:ℕ) ≠ 0 by decide)
  rw [show ∑ i, p i = 1-d by unfold d; ring] at h2
  have hc : 0 ≤ 5-4*(∑ i, p i^2)-4*d/3-2*d^2/3 := by nlinarith
  unfold surplus at hh ⊢
  linarith [mul_nonneg (sq_nonneg d) hc]

end TruthMines.Results.ErasureGap
