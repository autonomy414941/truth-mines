module

public import TruthMines.Results.StrictStability.Tables
public import TruthMines.Results.StrictStability.Radius

/-! No product in the reduction can grow without bound. Combined with
the lower estimate from a run, this puts every nonhalting instance on
the critical boundary. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Real

variable {E I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable (D : Device E I) (A : ClockMatrix U)

private theorem switches_bounded {M : ℕ} (hm : 0 < M) :
    ProductBounded (switches D A M) := by
  let B := exp (Fintype.card I*A.R + 210*((Fintype.card I:ℝ)*(budget A.C A.B*A.s)))
  have hb : 0 < B := exp_pos _
  refine ⟨max 1 B, lt_of_lt_of_le hb (le_max_right _ _),fun w i j => ?_⟩
  by_cases hw : w = []
  · rw [hw,wordProd_nil,Matrix.one_apply]
    split <;> norm_num
  refine le_trans ?_ (le_max_right _ _)
  by_cases h : wordProd (switches D A M) w i j = 0
  · simpa [h] using hb.le
  rw [(walk_of_entry D A M hm w i j h).2]
  refine (payload_upper D A w hw _ _).trans (exp_le_exp.mpr ?_)
  gcongr
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => A.fine.upper (tape D w i))

theorem display_bounded [Fintype E] {M : ℕ} (hm : 0 < M) :
    ProductBounded (display D A M) := by
  obtain ⟨C,hC,h⟩ := switches_bounded D A hm
  refine ⟨C,hC,fun w i j => ?_⟩
  rw [display,present_product]
  exact h _ _ _

end TruthMines.Results.StrictStability
