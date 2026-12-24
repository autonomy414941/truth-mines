module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.BlockValues

/-!
# The partner meets the rational embedding hypothesis at every parameter

The target lattice is U³ plus a single negative line, as in
Floccari, arXiv 2501.02315, Theorem 5.11. The extra coefficient
is 5c, so the embedding uses only one denominator, 2.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

def kummer (m : ℤ) : Sq 7 :=
  !![0,1,0,0,0,0,0;
     1,0,0,0,0,0,0;
     0,0,0,1,0,0,0;
     0,0,1,0,0,0,0;
     0,0,0,0,0,1,0;
     0,0,0,0,1,0,0;
     0,0,0,0,0,0,-m]

theorem kummer_apply (m : ℤ) (y : Fin 7 → ℚ) :
    form ℚ (kummer m) y =
      2*y 0*y 1 + 2*y 2*y 3 + 2*y 4*y 5 - (m : ℚ)*y 6^2 := by
  rw [form_apply]
  simp [scalar_apply,kummer,mulVec,dotProduct,Fin.sum_univ_succ]
  ring

def toKummer (h n : ℕ) : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun x := ![x 0,528*x 1,x 2,36784*(h : ℚ)*x 3,x 4,-(c n : ℚ)*x 4/2-(d n : ℚ)*x 5,x 5]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro t x
    funext i
    fin_cases i <;> simp <;> ring

theorem kummer_embedding (h n : ℕ) (hh : 0 < h) :
    ∃ m : ℤ, 0 < m ∧ ∃ f : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ),
      Function.Injective f ∧ ∀ x, form ℚ (kummer m) (f x) = form ℚ (R h n) x := by
  refine ⟨5*c n,by unfold c; positivity,toKummer h n,?_,?_⟩
  · intro x y he
    have h₁ := congrFun he 1
    have h₃ := congrFun he 3
    simp [toKummer,hh.ne'] at h₁ h₃
    funext i
    fin_cases i
    · exact congrFun he 0
    · exact h₁
    · exact congrFun he 2
    · exact h₃
    · exact congrFun he 4
    · exact congrFun he 6
  · intro x
    rw [kummer_apply,partner_apply]
    simp [toKummer]
    ring

end Pencil

end Bend

end

end TruthMines.ElevenTwist
