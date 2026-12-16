module

public import TruthMines.AdderRenyi.Geometric

/-!
# A product estimate for geometric means over random subsets
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRenyi

open Finset Function Real
open scoped Classical

open Sandglass

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

/-- At one step, only the masks containing the next coordinate have
nontrivial increments. Their total exponent is at most one. -/
private theorem increment (p : Law Ω) (q : Law (I → Bool)) (k : ℝ) (i : I)
    (hk : 0 ≤ k) (hki : q.mean (fun d ↦ if d i then k else 0) ≤ 1)
    (b : (I → Bool) → ℝ) (c : Ω → (I → Bool) → ℝ)
    (hb : ∀ d, 0 < b d) (hc : ∀ x d, 0 < c x d)
    (hmean : ∀ d, p.mean (fun x ↦ c x d) = b d)
    (hskip : ∀ d, d i = false → ∀ x, c x d = b d) :
    p.mean (fun x ↦ exp (k * q.mean (fun d ↦ log (c x d)))) ≤
      exp (k * q.mean (fun d ↦ log (b d))) := by
  let w (d : I → Bool) := if d i then k else 0
  let m := k * q.mean (fun d ↦ log (b d))
  have h (x : Ω) : exp (k * q.mean (fun d ↦ log (c x d))) ≤
      exp m * (1 + q.mean (fun d ↦ w d * (c x d * (b d)⁻¹ - 1))) := by
    let g d := log (c x d) - log (b d)
    have hg (d) : exp (g d) = c x d * (b d)⁻¹ := by
      rw [show g d = _ from rfl, exp_sub, exp_log (hc x d), exp_log (hb d), div_eq_mul_inv]
    have hed : q.mean (fun d ↦ w d * g d) = k * q.mean (fun d ↦ log (c x d)) - m := by
      have hh (d) : w d * g d = k * (log (c x d) - log (b d)) := by
        cases e : d i <;> simp [w, e, g, hskip]
      simp only [hh, q.mul, q.sub, mul_sub, m]
    have hh := geometric q w g (by intro d; unfold w; split <;> simp [hk]) hki
    simp only [hed, hg] at hh
    exact (show exp (k * q.mean (fun d ↦ log (c x d))) =
      exp m * exp (k * q.mean (fun d ↦ log (c x d)) - m) by
        rw [← exp_add]; ring_nf).trans_le (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
  refine (p.mono (fun x _ ↦ h x)).trans_eq ?_
  rw [p.mul, p.add, p.const, mean_comm]
  simp only [p.mul, p.sub, p.rmul, p.const, hmean, mul_inv_cancel₀ (hb _).ne',
    sub_self, mul_zero, q.const, add_zero, mul_one, m]

/-- Integrate a geometric mean of positive functions over independent coordinates.
A factor indexed by d ignores all coordinates outside d, and removing any one
coordinate integrates the factor in that coordinate. -/
theorem mask_moment (p : Law Ω) (q : Law (I → Bool)) (k : ℝ) (hk : 0 ≤ k)
    (hcover : ∀ i, q.mean (fun d ↦ if d i then k else 0) ≤ 1)
    (A : Finset I → (I → Ω) → (I → Bool) → ℝ)
    (hpos : ∀ J s d, 0 < A J s d)
    (hbase : ∀ s d, A ∅ s d = 1)
    (hmean : ∀ J i, i ∉ J → ∀ s d,
      p.mean (fun z ↦ A (insert i J) (update s i z) d) = A J s d)
    (hskip : ∀ J i, i ∉ J → ∀ s d, d i = false →
      ∀ z, A (insert i J) (update s i z) d = A J s d)
    (J : Finset I) :
    (iid I p).mean (fun s ↦ exp (k * q.mean (fun d ↦ log (A J s d)))) ≤ 1 := by
  induction J using Finset.induction_on with
  | empty => simp [hbase]
  | @insert i J hi ih =>
    rw [← resample p _ i]
    exact ((iid I p).mono (fun s _ ↦ increment p q k i hk (hcover i) (A J s)
      (fun z ↦ A (insert i J) (update s i z)) (hpos J s) (fun _ ↦ hpos _ _)
      (hmean J i hi s) (hskip J i hi s))).trans ih

end TruthMines.AdderRenyi
