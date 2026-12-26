module

public import TruthMines.Results.HighGirthDegeneracy.Weights

/-!
# Validity and the charge for crossing the cap
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.HighGirthDegeneracy

variable {V : Type*}

namespace Stage

variable {A : OrderData V} {x y : V} {S : Stage V} {a : ℚ}

theorem Valid.past (h : Valid A a S) (n : Next A S x)
    (hy : y ∉ S.todo) (b : Bool) : (update A S x b).w y = S.w y :=
  S.w_fixed (fun e => hy (h.future n.mem e)) b

theorem Valid.credit_step (h : Valid A a S) (n : Next A S x) (y : V) (b : Bool) :
    credit A (update A S x b) y =
      credit A S y * (if x ∈ A.pred y then 1 + 4*S.w x else 1) := by
  let f (T : Stage V) (z : V) := if z ∈ T.todo then 1 else 1 + 4*T.w z
  have eq (z : V) (hne : z ≠ x) : f (update A S x b) z = f S z := by
    by_cases hz : z ∈ S.todo
    · have hmem : z ∈ (update A S x b).todo := mem_erase.mpr ⟨hne, hz⟩
      simp only [f, hz, hmem, ite_true]
    · have hmem : z ∉ (update A S x b).todo := fun e => hz (mem_erase.mp e).2
      simp only [f, hmem, hz, h.past n hz, ite_false]
  change (∏ z ∈ A.pred y, f (update A S x b) z) = (∏ z ∈ A.pred y, f S z) * _
  by_cases e : x ∈ A.pred y
  · have hh : (∏ z ∈ (A.pred y).erase x, f (update A S x b) z) =
        ∏ z ∈ (A.pred y).erase x, f S z :=
      prod_congr rfl fun z hz => eq z (mem_erase.mp hz).1
    rw [← prod_erase_mul _ _ e, ← prod_erase_mul (A.pred y) (f S) e, hh, ite_eq_left e]
    have hx : x ∉ (update A S x b).todo := notMem_erase _ _
    simp only [f, n.mem, hx, ite_false, ite_true, w_self, mul_one]
  · rw [ite_eq_right e, mul_one]
    exact prod_congr rfl fun z hz => eq z (fun he => e (he ▸ hz))

private theorem square_compensation {p : ℚ} (h : 0 ≤ p) (h' : p ≤ 1/4) :
    1 ≤ (1-p)^2 * (1+4*p) := by
  have h1 : 0 ≤ p*(2-7*p+4*p^2) := mul_nonneg h (by nlinarith [sq_nonneg p])
  linarith

theorem Valid.square_step (h : Valid A a S) (x y : V) (b : Bool) :
    (update A S x b).w y ^ 2 ≤ S.w y ^ 2 *
      (if x ∈ A.pred y then 1 + 4*S.w x else 1) := by
  have hx := (h.bounded x).1
  by_cases e : x ∈ A.pred y
  · rw [ite_eq_left e]
    by_cases t : S.w y ≤ 1/4
    · simp only [update, ite_eq_left (And.intro e t)]
      cases b
      · simp only [Bool.false_eq_true, ite_false, div_pow]
        rw [div_le_iff₀ (pow_pos (S.rest_pos x) 2)]
        have hh : 1 ≤ (1-S.prob x)^2 * (1+4*S.w x) :=
          (square_compensation (h.prob_nonneg x) (S.prob_small x)).trans
            (mul_le_mul_of_nonneg_left (by linarith [h.prob_le x]) (sq_nonneg _))
        nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (S.w y))]
      · simp only [ite_true, zero_pow (by decide : 2 ≠ 0)]
        positivity
    · have hn : ¬ (x ∈ A.pred y ∧ S.w y ≤ 1/4) := fun j => t j.2
      simp only [update, ite_eq_right hn]
      exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  · rw [S.w_fixed e, ite_eq_right e, mul_one]

theorem Valid.bounds_step (h : Valid A a S) (x y : V) (b : Bool) :
    0 ≤ (update A S x b).w y ∧ (update A S x b).w y ≤ 1/2 := by
  have hz := (h.bounded y).1
  by_cases e : x ∈ A.pred y ∧ S.w y ≤ 1/4
  · simp only [update, ite_eq_left e]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨div_nonneg hz (S.rest_pos x).le,
        (div_le_iff₀ (S.rest_pos x)).mpr (by linarith [S.prob_small x, e.2])⟩
    · norm_num
  · simp only [update, ite_eq_right e]
    exact h.bounded y

theorem Valid.advance (h : Valid A a S) (n : Next A S x) (b : Bool)
    (ok : b = true → 0 < S.prob x) : Valid A a (update A S x b) := by
  constructor
  · intro y z hz he
    have hz' := (mem_erase.mp hz).2
    refine mem_erase.mpr ⟨?_, h.future hz' he⟩
    intro eq
    subst y
    exact n.ready he hz'
  · exact fun y => h.bounds_step x y b
  · intro y
    rw [h.credit_step n y b, ← mul_assoc]
    refine (h.square_step x y b).trans (mul_le_mul_of_nonneg_right (h.paid y) ?_)
    have hx := (h.bounded x).1
    split <;> positivity
  · intro y hy
    have old (hs : y ∈ S.picked) : y ∉ (update A S x b).todo ∧
        0 < (update A S x b).w y ∧ (update A S x b).w y ≤ 1/4 := by
      obtain ⟨hn, hu⟩ := h.decided hs
      rw [h.past n hn b]
      exact ⟨fun hm => hn (mem_erase.mp hm).2, hu⟩
    cases b
    · exact old hy
    · rcases mem_insert.mp hy with rfl | hy
      · rw [w_self]
        refine ⟨notMem_erase _ _, (ok rfl).trans_le (h.prob_le _), ?_⟩
        have hpos := ok rfl
        unfold prob at hpos
        split at hpos
        · assumption
        · exact False.elim (lt_irrefl _ hpos)
      · exact old hy
  · intro y z hz he
    by_cases e : x ∈ A.pred y ∧ S.w y ≤ 1/4
    · simp only [update, ite_eq_left e]
      cases b
      · rcases h.blocked hz he with h0 | hlarge
        · simp [h0]
        · exact False.elim (e.2.not_gt hlarge)
      · simp
    · simp only [update, ite_eq_right e]
      cases b
      · exact h.blocked hz he
      · rcases mem_insert.mp hz with rfl | hz
        · exact Or.inr (lt_of_not_ge (fun ht => e ⟨he, ht⟩))
        · exact h.blocked hz he

end Stage

end TruthMines.Results.HighGirthDegeneracy
