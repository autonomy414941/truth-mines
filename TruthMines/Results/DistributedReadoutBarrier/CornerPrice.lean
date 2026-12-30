module
public import TruthMines.Results.DistributedReadoutBarrier.CornerOdd
public import TruthMines.Results.DistributedReadoutBarrier.CornerBridge
public import TruthMines.Results.DistributedReadoutBarrier.CornerEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Split the cost between the interior and the endpoints. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Real
variable {α : Type} [Fintype α] [DecidableEq α] {S : ℕ → ColSpace α}
  {d i j : ℕ} {A B x θ φ ψ : ℝ} {C D X : Op α}

public theorem balance (hs : Monotone S) (hd : 0 < d) (x : ℝ) (v : α → ℂ) :
    vectorNormSq (scaleOp S d x *ᵥ v) + (1-x^2)*vectorNormSq (ends S d *ᵥ v) =
      vectorNormSq v := by
  have h := congrArg (fun L => energy L v) (square hs hd x)
  simpa only [plus,times,square_energy (scale_adj S d x),square_energy (ends_adj S d),identity] using h

public theorem interior (hs : Monotone S) (ha : angles d A B x θ φ ψ)
    (hw : width C A) (hc : advances S d C) (v : α → ℂ) :
    |energy (both (turn S d θ φ) C) v - 2*energy C v| ≤
      2*A*(1-cos θ)*vectorNormSq (scaleOp S d x *ᵥ v) := by
  have he := congrArg (fun L => energy L v) (both_common hs ha hw hc)
  simp only [minus,twice,times] at he
  have hg := moved (C-Z S d*C*Z S d) (scaleOp S d x) v
  rw [scale_adj] at hg
  have hp := sub_nonneg.mpr (cos_le_one θ)
  rw [he,hg,abs_mul,abs_neg,abs_of_nonneg hp]
  have h := mul_le_mul_of_nonneg_left (odd_bound hs hw d (scaleOp S d x *ᵥ v)) hp
  linarith only [h]

public theorem boundary (hs : Monotone S) (ha : angles d A B x θ φ ψ)
    (hx : bridge S d X) (hk : ψ = 0 ∨ bounded (X+Xᴴ) B) (v : α → ℂ) :
    |energy (both (turn S d θ φ) (X+Xᴴ)) v + 2*energy (X+Xᴴ) v| ≤
      2*A*(1-cos θ)*((1-x^2)*vectorNormSq (ends S d *ᵥ v)) := by
  have hd : 0 < d := by have := ha.1; omega
  have he := moved (X+Xᴴ) (ends S d) v
  rw [ends_adj,on_ends hs hd hx] at he
  have hp := sub_nonneg.mpr (cos_le_one ψ)
  rw [both_bridge hs ha hx, times,he, show ∀ a b : ℝ, 2*(-a)*b+2*b=2*(1-a)*b from by
    intro a b; ring,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hp)]
  have h0 := mul_le_mul_of_nonneg_right ha.2.2.2.2.2.2.2 (vnorm_nonneg (ends S d *ᵥ v))
  rcases hk with hk|hk
  · rw [hk,cos_zero] at h0 ⊢
    linarith only [h0]
  · have h := mul_le_mul_of_nonneg_left (hk (ends S d *ᵥ v)) hp
    linarith only [h,h0]

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
