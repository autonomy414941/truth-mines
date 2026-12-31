module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.CornerPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
/-! Uniform conjugation and ensemble transfer for a change in the sign of the corner. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open Corner

variable {α : Type} [Fintype α] [DecidableEq α] {U G H : Op α} {e : ℝ}

public theorem twoPhases.transfer (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (h : twoPhases U Uᴴ G H e) : transfer G H e := by
  intro k v
  have ht := sum_le_sum (s:=univ) (fun j => fun _ => (abs_le.mp (h (v j))).2)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at ht
  unfold ensemble
  by_cases ha : ∑ j,energy H (U *ᵥ v j) ≤ ∑ j,energy G (v j) + e * ∑ j,vectorNormSq (v j)
  · exact ⟨U,hu,hu',ha⟩
  · exact ⟨Uᴴ,by rw [Matrix.conjTranspose_conjTranspose,hu'],
      by rw [Matrix.conjTranspose_conjTranspose,hu],by linarith⟩

omit [DecidableEq α] in
private theorem sum_plus (U G H : Op α) : Corner.both U (G+H) = Corner.both U G + Corner.both U H := by
  unfold Corner.both
  simp only [Matrix.mul_add,Matrix.add_mul]
  abel

omit [DecidableEq α] in
private theorem sum_minus (U G H : Op α) : Corner.both U (G-H) = Corner.both U G - Corner.both U H := by
  unfold Corner.both
  simp only [Matrix.mul_sub,Matrix.sub_mul]
  abel

public theorem corner_uniform {S : ℕ → ColSpace α} {d : ℕ}
    {A B x θ φ ψ : ℝ} {C D X : Op α}
    (ha : angles d A B x θ φ ψ) (hs : Monotone S)
    (hw : width C A) (hc : advances S d C) (hf : fixed S d D) (hx : bridge S d X)
    (hk : ψ = 0 ∨ bounded (X+Xᴴ) B) :
    pair (turn S d θ φ) (C+D+(X+Xᴴ)) (C+D-(X+Xᴴ)) (A*(1-Real.cos θ)) := by
  have hu := turn_unitary hs d θ φ
  have hu' := mul_eq_one_comm.mp hu
  have ht (v : α → ℂ) :=
    congrArg (fun z => 2*A*(1-Real.cos θ)*z) (balance hs (by have := ha.1; omega : 0 < d) x v)
  have h1 (v : α → ℂ) := abs_le.mp (interior hs ha hw hc v)
  have h2 (v : α → ℂ) := abs_le.mp (boundary hs ha hx hk v)
  have hy : twoPhases (turn S d θ φ) (turn S d θ φ)ᴴ (C+D+(X+Xᴴ)) (C+D-(X+Xᴴ))
      (A*(1-Real.cos θ)) := by
    intro v
    rw [← both_energy,sum_minus,sum_plus,both_fixed hs hf,minus,plus,twice,
      plus (C+D),plus C,abs_le]
    constructor <;> linarith only [ht v,h1 v,h2 v]
  have hn : twoPhases (turn S d θ φ) (turn S d θ φ)ᴴ (C+D-(X+Xᴴ)) (C+D+(X+Xᴴ))
      (A*(1-Real.cos θ)) := by
    intro v
    rw [← both_energy,sum_plus,sum_plus,both_fixed hs hf,plus,plus,twice,
      minus (C+D),plus C,abs_le]
    constructor <;> linarith only [ht v,h1 v,h2 v]
  exact ⟨hu,hu',hy,hn,hy.transfer hu hu',hn.transfer hu hu'⟩
public theorem corner_verified : Claim.corner := by
  intro d A B x θ φ ψ ha α _ _ S hs
  exact ⟨turn S d θ φ,fun _ _ _ => corner_uniform ha hs⟩

end
end TruthMines.Results.DistributedReadoutBarrier
