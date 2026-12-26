module

public import TruthMines.Results.FiniteSums.Mask
public import TruthMines.Results.FiniteSums.Moment

/-!
# Bounding a masked slice by the power sums of its two parts
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

theorem atom_pair (u v : Law G) {x : G} (hx : x ∈ u.s) (y : G) :
    u.p x * v.p y ≤ (u.plus v).p (x+y) := by
  rw [plus_p, E]
  simpa only [add_sub_cancel_left] using
    (single_le_sum (f := fun z ↦ u.p z * v.p (x+y-z))
      (fun z _ ↦ mul_nonneg (u.nn z) (v.nn _)) hx)

private theorem pair_term (u v : Law G) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    {x : G} (hx : x ∈ u.s) (y : G) :
    2 * (u.p x * (v.p y * (u.plus v).p (x+y) ^ (a-1))) ≤
      u.p x ^ (a+a) + v.p y ^ (a+a) := by
  by_cases hy : y ∈ v.s
  · have hp := mul_pos (u.pos hx) (v.pos hy)
    have h := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hp (atom_pair u v hx y) (sub_nonpos.mpr ha')) hp.le
    rw [rpow_sub_one hp.ne',mul_div_cancel₀ _ hp.ne',mul_rpow (u.nn _) (v.nn _)] at h
    rw [rpow_add (u.pos hx),rpow_add (v.pos hy)]
    nlinarith [sq_nonneg (u.p x ^ a - v.p y ^ a)]
  · rw [v.outside hy, zero_rpow (by linarith : a+a ≠ 0)]
    simpa using rpow_nonneg (u.nn x) (a+a)

private theorem slice (u v : Law G) (t c : G) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (u.E fun x ↦ v.E fun y ↦
      if c+x-y = t then (u.plus v).p (x+y) ^ (a-1) else 0) ≤
      (u.M (a+a) + v.M (a+a)) / 2 := by
  let f (x : G) := c+x-t
  have he (x : G) :
      (v.E fun y ↦ if c+x-y = t then (u.plus v).p (x+y) ^ (a-1) else 0) =
      v.p (f x) * (u.plus v).p (x+f x) ^ (a-1) := by
    rw [← test]
    apply v.congr
    intro y _
    have hi : c+x-y = t ↔ y = f x := by unfold f; rw [sub_eq_iff_eq_add',eq_sub_iff_add_eq,eq_comm]
    rw [hi]
    split <;> simp_all
  simp_rw [he]
  apply le_div_iff₀ (by norm_num : (0:ℝ)<2) |>.mpr
  rw [mul_comm, E, mul_sum]
  have h := sum_le_sum (s := u.s) fun x hx ↦ pair_term u v ha ha' hx (f x)
  rw [sum_add_distrib] at h
  exact h.trans (add_le_add le_rfl (v.M_sum (by linarith) u.s f (fun x y h ↦ by
    simpa [f] using h)))

theorem Fair.doubling {q : Law G} (hq : q.Fair) (t : G) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ (u v : Law G), u.Fair ∧ v.Fair ∧ q = u.plus v ∧
      q.p t * q.M a ≤ (u.M (a+a) + v.M (a+a)) / 2 := by
  obtain ⟨u,v,c,hu,hv,he,hb⟩ :=
    hq.select (fun x y ↦ if y = t then q.p x ^ (a-1) else 0)
  refine ⟨u,v,hu,hv,he,?_⟩
  simp only [D, test, mul] at hb
  rw [M_eq]
  subst q
  exact hb.trans (slice u v t c ha ha')

end Law

end TruthMines.Results.FiniteSums
