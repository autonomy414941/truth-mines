module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Coefficients

/-!
# The value of each trace form in the common quadratic basis
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

variable (K : Type) [Field K]

def headForm (h : ℕ) (x : Fin 6 → K) : K :=
  -48*x 0^2 + 384*x 0*x 1 - 240*x 1^2 -
    (h : K)*(3344*x 2^2 - 26752*x 2*x 3 + 16720*x 3^2)

set_option maxHeartbeats 480000 in
theorem source_apply (h n : ℕ) (x : Fin 6 → K) :
    form K (Q h n) x = headForm K h x -
      (a n : K)*x 4^2 + 2*(b n : K)*x 4*x 5 - 5*(a n : K)*x 5^2 := by
  rw [form_apply]
  simp [scalar_apply,Q,A,B,middle,headForm,a,b,Entries.read,mulVec,dotProduct,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 480000 in
theorem partner_apply (h n : ℕ) (x : Fin 6 → K) :
    form K (R h n) x = 1056*x 0*x 1 + 73568*(h : K)*x 2*x 3 -
      (c n : K)*x 4^2 - 2*(d n : K)*x 4*x 5 - 5*(c n : K)*x 5^2 := by
  rw [form_apply]
  simp [scalar_apply,R,C,D,middleTwist,c,d,Entries.read,mulVec,dotProduct,Fin.sum_univ_succ]
  ring

end Pencil

end Bend

end

end TruthMines.ElevenTwist
