import TruthMines.Core.Algebra.PolynomialStrength
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.Ring

/-! The six Plücker coordinates in three complementary pairs. -/

namespace TruthMines.MultilinearStrength
open Finset TruthMines.Core.Algebra.PolynomialStrength
noncomputable section

abbrev Four (R : Type) := Fin 4 → R
abbrev V (R : Type) := Hyper (Fin 4) R
abbrev W (R : Type) := Hyper (Fin 3) R
abbrev Double (R : Type) := W R × W R

variable {R : Type} [CommRing R]

def dot (a b : Four R) := ∑ i, a i * b i
def pf (a : W R) := ∑ i, a.1 i * a.2 i
def pol (u v : W R) := ∑ i, (u.1 i * v.2 i + u.2 i * v.1 i)

def blade (x y : Four R) : W R :=
  (![x 0*y 1 - x 1*y 0, x 0*y 2 - x 2*y 0, x 0*y 3 - x 3*y 0],
   ![x 2*y 3 - x 3*y 2, x 3*y 1 - x 1*y 3, x 1*y 2 - x 2*y 1])

theorem blade_alt (x y : Four R) : blade y x = - blade x y := by
  ext i <;> fin_cases i <;> simp [blade] <;> ring

theorem pf_blade (x y : Four R) : pf (blade x y) = 0 := by
  simp [pf,blade,Fin.sum_univ_succ]
  ring

theorem pf_add (x y : W R) : pf (x + y) = pf x + pf y + pol x y := by
  simp [pf,pol,Fin.sum_univ_succ]
  ring

theorem pf_mix (u v : W R) : pf (u + v.swap) + pf (u.swap - v) = 2 * (pf u + pf v) := by
  simp [pf,Fin.sum_univ_succ]
  ring

theorem pol_repeat (x y z : Four R) : pol (blade x y) (blade x z) = 0 := by
  simp [pol,blade,Fin.sum_univ_succ]
  ring

theorem pol_star (x y z w : Four R) :
    pol (blade x y).swap (blade z w) = dot x z * dot y w - dot x w * dot y z := by
  simp [pol,blade,dot,Fin.sum_univ_succ]
  ring

variable {K : Type} [Field K]

def exterior : Four K →ₗ[K] Four K →ₗ[K] W K :=
  LinearMap.mk₂ K blade
    (by intros; ext i <;> fin_cases i <;> simp [blade] <;> ring)
    (by intros; ext i <;> fin_cases i <;> simp [blade] <;> ring)
    (by intros; ext i <;> fin_cases i <;> simp [blade] <;> ring)
    (by intros; ext i <;> fin_cases i <;> simp [blade] <;> ring)

@[simp] theorem exterior_apply (x y : Four K) : exterior x y = blade x y := rfl

theorem pf_polar (x y : W K) : pf (x + y) = pf x + pf y + pair _ _ x y :=
  pf_add x y

theorem dot_comm (x y : Four R) : dot x y = dot y x := by simp [dot,mul_comm]

@[simp] theorem dot_unit (x : Four K) (i : Fin 4) : dot x (Pi.single i 1) = x i := by
  simp [dot,Pi.single_apply]

end
end TruthMines.MultilinearStrength
