module

public import TruthMines.AdderRenyi.Cancellation
public import TruthMines.AdderRenyi.Convolution

/-!
# A fractional moment estimate for the likelihood ratio
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRenyi

open Finset Function Real
open scoped Classical

open Sandglass

variable {I : Type} [Fintype I] [DecidableEq I]
  (p q : Law (I → Bool)) (v : Tilt)

private theorem expectation_ratio (f : (I → Fin 3) → ℝ) :
    (iid I v.sumLaw).mean (fun s ↦ (mass p q s / reference s) * f s) =
      q.mean (fun y ↦ p.mean (fun x ↦ (∏ i, v.ratio (output x y i)) * f (output x y))) := by
  rw [← sum_mass p q (fun s ↦ (∏ i, v.ratio (s i)) * f s), Law.mean]
  apply sum_congr rfl
  intro s _
  simp only [iid, Tilt.ratio, prod_div_distrib, reference]
  ring

/-- Uniform maximization for a range of product weights. -/
theorem ratio_moment {a : ℝ} (ha : 0 < a) (hu : a < 1)
    (hcover : (1 - v.t) * (a / (1 - a)) ≤ 1) :
    (iid I v.sumLaw).mean (fun s ↦ (mass p q s / reference s) ^ a) ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε he
  let k := a / (1 - a)
  have hk : 0 ≤ k := div_nonneg ha.le (sub_pos.mpr hu).le
  let r := iid I v.sumLaw
  have hc : r.mean (fun s ↦ mass p q s / reference s * exp (-logScore p v ε s)) ≤ 1 + ε := by
    rw [expectation_ratio]
    exact q.mean_le (fun y _ ↦ cancel_bound p he v y)
  have hm := score_moment p he v k hk hcover
  have h := r.mono (fun s _ ↦ split_power ha hu
    (div_nonneg (mass_nonneg p q s) (reference_pos s).le) (logScore p v ε s))
  rw [r.add, r.mul, r.mul] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hc ha.le)
    (mul_le_mul_of_nonneg_left hm (sub_pos.mpr hu).le)).trans ?_)
  nlinarith

end TruthMines.AdderRenyi
