module

public import TruthMines.Results.CompleteIntersectionCylinderBound.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lowering a maximal degree in the Hilbert function count
-/

public section

namespace TruthMines.Results.CompleteIntersectionCylinderBound

variable {c d a : ℕ} {l : List ℕ}

private theorem two_terms (c : ℕ) (l : List ℕ) (ha : 2 ≤ a) (j : ℤ) :
    hilbert c l j + hilbert c l (j-1) ≤ hilbert c (a :: l) j := by
  induction a, ha using Nat.le_induction with
  | base => rw [hilbert_two_cons]
  | succ a _ ih =>
    rw [hilbert_succ]
    exact ih.trans (le_add_of_nonneg_right (hilbert_nonneg _ _ _))

private theorem nil_pos (c j : ℕ) : 0 < hilbert c [] j := by
  rw [hilbert_nil]
  exact_mod_cast Nat.choose_pos (show c ≤ c+j by omega)

private theorem nil_two (hc : 1 ≤ c) : (c:ℤ) + 2 ≤ hilbert c [] 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, c = u+1 := ⟨c-1, by omega⟩
  have h := hilbert_diff u [] 2
  rw [show (2:ℤ)-1 = 1 by decide, hilbert_linear_term _ (by simp)] at h
  rw [nonlinear] at h
  have hp : 0 < hilbert u [] 2 := nil_pos u 2
  omega

private theorem nil_three (hc : 1 ≤ c) : (c:ℤ) + 3 ≤ hilbert c [] 3 := by
  have h2 := nil_two hc
  obtain ⟨u, rfl⟩ : ∃ u, c = u+1 := ⟨c-1, by omega⟩
  have h := hilbert_diff u [] 3
  rw [show (3:ℤ)-1 = 2 by decide] at h
  have hp : 0 < hilbert u [] 3 := nil_pos u 3
  omega

/-- A cubic coefficient bound sufficient for the descent in every degree above two. -/
private theorem large_four (hc : 1 ≤ c) (hl : ∀ a ∈ l, 1 ≤ a) :
    (c : ℤ) + 3 + 2 * nonlinear l ≤ hilbert c l 3 ∧
    nonlinear l * ((c:ℤ)+2+nonlinear l) < hilbert c l 4 := by
  induction l with
  | nil =>
    have h4 : 0 < hilbert c [] 4 := nil_pos c 4
    simpa [nonlinear] using And.intro (nil_three hc) h4
  | cons a l ih =>
    have ht : ∀ a ∈ l, 1 ≤ a := fun a h => hl a (by simp [h])
    obtain ⟨h3, h4⟩ := ih ht
    rcases (hl a (by simp)).eq_or_lt with rfl | h
    · simpa [nonlinear, hilbert_one_cons] using And.intro h3 h4
    have hb : 2 ≤ a := by omega
    rw [nonlinear, ite_eq_left hb]
    have h2 := hilbert_mono hc l (show (1:ℤ) ≤ 2 by omega)
    rw [hilbert_linear_term c ht] at h2
    have t := two_terms c l hb 3
    have u := two_terms c l hb 4
    rw [show (3:ℤ)-1 = 2 by omega] at t
    rw [show (4:ℤ)-1 = 3 by omega] at u
    constructor
    · have := nonlinear_nonneg l
      omega
    · linarith

private theorem sum_bound (a c : ℕ) (ha : 2 ≤ a) (hc : 1 ≤ c)
    (t : List ℕ) (h : ∀ b ∈ t, b ≤ a+1) :
    (t.map fun b : ℕ => hilbert c l ((b:ℤ)-a)).sum ≤ nonlinear t * hilbert c l 1 := by
  induction t with
  | nil => simp [nonlinear]
  | cons b t ih =>
    have hv := h b (by simp)
    have ht := ih fun y hy => h y (by simp [hy])
    rw [List.map_cons, List.sum_cons, nonlinear]
    by_cases hb : 2 ≤ b
    · rw [ite_eq_left hb, add_mul, one_mul]
      have hm := hilbert_mono hc l (show (b:ℤ)-a ≤ 1 by omega)
      omega
    · rw [ite_eq_right hb, add_zero, hilbert_neg _ _ (show (b:ℤ)-a < 0 by omega), zero_add]
      exact ht

theorem higher_drop (hc : 2 ≤ c) (ha : 2 ≤ a) (hd : 2*(a+1) ≤ d)
    (hl : ∀ b ∈ l, 1 ≤ b ∧ b ≤ a+1) :
    dimension c d ((a+1) :: l) < dimension c d (a :: l) := by
  have ht : ∀ b ∈ l, 1 ≤ b := fun b h => (hl b h).1
  have hb := sum_bound (l := l) a c ha (by omega) l (fun b h => (hl b h).2)
  rw [hilbert_linear_term c ht] at hb
  obtain ⟨p, rfl⟩ : ∃ p, c = p+1 := ⟨c-1, by omega⟩
  have h4 := (large_four (c := p) (by omega) ht).2
  have hu := hilbert_mono (show 1 ≤ p by omega) l
    (show (4:ℤ) ≤ ((a+1:ℕ):ℤ)+1 by omega)
  have hv := hilbert_mono (show 1 ≤ p+1 by omega) l
    (show ((a+1:ℕ):ℤ)+1 ≤ (d:ℤ)-a by omega)
  have hf := hilbert_diff p l (((a+1:ℕ):ℤ)+1)
  rw [add_sub_cancel_right] at hf
  apply sub_pos.mp
  rw [dimension_step]
  rw [Nat.cast_add, Nat.cast_one] at hb
  linarith

private theorem quad_gap (hc : 2 ≤ c) (hd : 4 ≤ d)
    (hl : ∀ b ∈ l, b = 1 ∨ b = 2) :
    (c:ℤ) + 1 + 2 * nonlinear l ≤ hilbert c l 2 - hilbert c l 1 ∧
    hilbert c [] ((d:ℤ)-1) - hilbert c [] 2 + nonlinear l * ((c:ℤ) + nonlinear l) ≤
      hilbert c l ((d:ℤ)-1) - hilbert c l 2 := by
  induction l with
  | nil =>
    rw [nonlinear]
    refine ⟨?_, by simp⟩
    obtain ⟨p, rfl⟩ : ∃ p, c = p+1 := ⟨c-1, by omega⟩
    have h := hilbert_diff p [] 2
    rw [show (2:ℤ)-1 = 1 by omega] at h
    have h2 := nil_two (show 1 ≤ p by omega)
    omega
  | cons b l ih =>
    have ht : ∀ b ∈ l, b = 1 ∨ b = 2 := fun b h => hl b (by simp [h])
    obtain ⟨hi,hj⟩ := ih ht
    rcases hl b (by simp) with rfl | rfl
    · simpa [nonlinear,hilbert_one_cons] using And.intro hi hj
    have hp : ∀ b ∈ l, 1 ≤ b := by
      intro b h
      rcases ht b h with rfl | rfl <;> decide
    have h1 := hilbert_linear_term c hp
    have hn := nonlinear_nonneg l
    have hm := hilbert_mono (show 1 ≤ c by omega) l
      (show (2:ℤ) ≤ (d:ℤ)-1-1 by omega)
    simp only [nonlinear, le_refl, ↓reduceIte, hilbert_two_cons, sub_self,
      show (2:ℤ)-1 = 1 by omega, hilbert_zero c hp]
    exact ⟨by omega, by linarith⟩

private theorem quad_sum (c : ℕ) (l : List ℕ) (hp : ∀ b ∈ l, 1 ≤ b)
    (t : List ℕ) (ht : ∀ b ∈ t, b = 1 ∨ b = 2) :
    (t.map fun b : ℕ => hilbert c l ((b:ℤ)-1)).sum =
      t.length + nonlinear t * ((c:ℤ) + nonlinear l) := by
  induction t with
  | nil => simp [nonlinear]
  | cons b t ih =>
    have h := ih fun a ha => ht a (by simp [ha])
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, h, nonlinear]
    rcases ht b (by simp) with rfl | rfl
    · norm_num [hilbert_zero c hp]
      ring
    · norm_num [hilbert_linear_term c hp]
      ring

theorem quad_drop (hc : 2 ≤ c) (hd : 4 ≤ d)
    (hr : c * (l.length + 1) + c + 1 < (c+d).choose c)
    (hl : ∀ b ∈ l, b = 1 ∨ b = 2) :
    dimension c d (2 :: l) ≤ dimension c d (1 :: l) ∧
    (dimension c d (2 :: l) = dimension c d (1 :: l) →
        c = 2 ∧ d = 4 ∧ l.length + 1 = 5) := by
  have hp : ∀ b ∈ l, 1 ≤ b := by
    intro b h
    rcases hl b h with rfl | rfl <;> decide
  obtain ⟨hs,he⟩ := binomial_cutoff hc hd hr
  have hq := (quad_gap hc hd hl).2
  have hm := dimension_step c d 1 l
  norm_num only [Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd] at hm
  rw [quad_sum c l hp l hl] at hm
  rw [Nat.cast_add, Nat.cast_one] at hs he
  constructor
  · linarith
  · intro h
    apply he
    linarith

end TruthMines.Results.CompleteIntersectionCylinderBound
