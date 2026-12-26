module

public import TruthMines.Results.FiniteSums.Moment

/-!
# Shannon gain from one coin as a logarithmic prediction reward
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

def gain (q : Law G) (b : G) := ((coin b).plus q).H - q.H

def reward (b : G) (l m : G → ℝ) (x : G) :=
  (log (l x) + log (m (b+x))) / 2

omit [AddCommGroup G] in
private theorem score_le (q r : Law G) (t : G → G) (l : G → ℝ) (ht : Injective t)
    (hl : ∀ x, 0 ≤ l x)
    (hp : ∀ x ∈ q.s, 0 < r.p (t x) ∧ 0 < l (t x)) :
    q.E (fun x ↦ log (l (t x))) ≤
      q.E (fun x ↦ -log (r.p (t x))) - q.H + r.E l - 1 := by
  have hh (x : G) (hx : x ∈ q.s) :
      q.p x * log (l (t x)) ≤ q.p x * -log (r.p (t x)) -
        q.p x * -log (q.p x) + r.p (t x) * l (t x) - q.p x := by
    obtain ⟨hr,hl'⟩ := hp x hx
    have hu := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (div_pos (mul_pos hr hl') (q.pos hx))) (q.nn x)
    rw [log_div (mul_pos hr hl').ne' (q.pos hx).ne', log_mul hr.ne' hl'.ne',
      sub_mul, sub_mul, div_mul_cancel₀ _ (q.pos hx).ne'] at hu
    linarith
  have he := sum_le_sum hh
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, q.total] at he
  refine he.trans (sub_le_sub (add_le_add le_rfl ?_) le_rfl)
  rw [← sum_image (f := fun x ↦ r.p x * l x) ht.injOn]
  exact sum_le_sum_of_subset_of_nonneg (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (r.mem _).mpr (hp y hy).1) (fun x _ _ ↦ mul_nonneg (r.nn _) (hl _))

theorem reward_le (q : Law G) (b : G) (l m : G → ℝ)
    (hl : ∀ x, 0 ≤ l x) (hm : ∀ x, 0 ≤ m x)
    (ht : ∀ x, l x + m x ≤ 2)
    (hp : ∀ x ∈ q.s, 0 < l x ∧ 0 < m (b+x)) :
    q.E (reward b l m) ≤ q.gain b := by
  let r := (coin b).plus q
  have h₀ := score_le q r id l injective_id hl (fun x hx ↦ ⟨by
    simp only [r, id, p_step]; linarith [q.pos hx,q.nn (x-b)],(hp x hx).1⟩)
  have h₁ := score_le q r (fun x ↦ b+x) m (add_right_injective b) hm (fun x hx ↦ ⟨by
    simp only [r, p_step, add_sub_cancel_left]; linarith [q.pos hx,q.nn (b+x)], (hp x hx).2⟩)
  have hw : r.E l + r.E m ≤ 2 := by rw [← add]; exact r.bound fun x _ ↦ ht x
  have he : r.H = (q.E (fun x ↦ -log (r.p x)) +
      q.E (fun x ↦ -log (r.p (b+x)))) / 2 := E_step _ _ _
  unfold reward
  rw [split, gain]
  change _ ≤ r.H - q.H
  simp only [id] at h₀
  linarith

theorem gain_nn (q : Law G) (b : G) : 0 ≤ q.gain b := by
  have he : reward b (fun _ ↦ 1) (fun _ ↦ 1) = fun _ ↦ 0 := by funext x; simp [reward]
  simpa [he] using reward_le q b (fun _ ↦ 1) (fun _ ↦ 1)
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)

end Law

end TruthMines.Results.FiniteSums
