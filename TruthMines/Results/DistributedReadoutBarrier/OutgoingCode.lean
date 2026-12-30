module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Outgoing
public import TruthMines.Results.DistributedReadoutBarrier.SourceGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The cross matrix condition follows from ordinary erasure compression. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Frame

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Frame α β} {E : PortTests β} {q : ℕ}


omit [DecidableEq α] [Fintype α] [DecidableEq β] in
private theorem cross_code {k : ℕ} {V : Bool → Matrix β (Fin k) ℂ}
    {A : Op β} {C : Op (Fin k)} (h : ∀ a b, (V a)ᴴ * A * V b = if a = b then C else 0) :
    ((V false)ᴴ+(V true)ᴴ) * A * (V false-V true) = 0 := by
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub,h,h,h,h]
  simp

omit [DecidableEq α] in
public theorem cross (h : M.sends E q) : M.privateOn E q := by
  obtain ⟨hm,k,V,hV,hb⟩ := h
  refine ⟨hm,?_⟩
  intro S hs A ha y z
  obtain ⟨C,hC⟩ := hV S hs A ha
  obtain ⟨L,R,hy⟩ := hb y
  obtain ⟨J,K,hz⟩ := hb z
  have hp : M.plus y = (L+R) * ((V false)ᴴ + (V true)ᴴ) := by
    simp only [plus,hy,Bool.not_false,Bool.not_true,Matrix.add_mul,Matrix.mul_add]
    abel
  have hn : M.minus z = (J-K) * ((V false)ᴴ - (V true)ᴴ) := by
    simp only [minus,hz,Bool.not_false,Bool.not_true,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [hp,hn,Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc (L+R),Matrix.mul_assoc (L+R),← Matrix.mul_assoc _ (V false-V true),
    cross_code hC, Matrix.zero_mul,Matrix.mul_zero]

end Frame

end
end TruthMines.Results.DistributedReadoutBarrier
