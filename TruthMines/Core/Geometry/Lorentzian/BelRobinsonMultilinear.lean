module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinson
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The four-linear physical Bel–Robinson tensor

Bundle the existing contraction itself, without demanding Weyl symmetries.
The evaluation is definitionally the project's original four-field formula.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CovariantFour
section Tensor
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
theorem eval_slot0 (W : CovariantFour V) (u v w z x : V) :
    W.toLinearMap ![u,v,w,z] (0 : Fin 4) x = W.eval x v w z := by
  change W (Function.update ![u,v,w,z] 0 x) = W ![x,v,w,z]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem eval_add0 (W : CovariantFour V) (u v w z h : V) :
    W.eval (u+h) v w z = W.eval u v w z + W.eval h v w z := by
  simpa only [eval_slot0] using map_add (W.toLinearMap ![u,v,w,z] (0 : Fin 4)) u h

private theorem eval_smul0 (W : CovariantFour V) (u v w z : V) (r : ℝ) :
    W.eval (r • u) v w z = r * W.eval u v w z := by
  simpa only [eval_slot0,smul_eq_mul] using map_smul (W.toLinearMap ![u,v,w,z] (0 : Fin 4)) r u

theorem eval_slot1 (W : CovariantFour V) (u v w z x : V) :
    W.toLinearMap ![u,v,w,z] (1 : Fin 4) x = W.eval u x w z := by
  change W (Function.update ![u,v,w,z] 1 x) = W ![u,x,w,z]
  congr 1
  funext i
  fin_cases i <;> simp



theorem eval_slot2 (W : CovariantFour V) (u v w z x : V) :
    W.toLinearMap ![u,v,w,z] (2 : Fin 4) x = W.eval u v x z := by
  change W (Function.update ![u,v,w,z] 2 x) = W ![u,v,x,z]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem eval_add2 (W : CovariantFour V) (u v w z h : V) :
    W.eval u v (w+h) z = W.eval u v w z + W.eval u v h z := by
  simpa only [eval_slot2] using map_add (W.toLinearMap ![u,v,w,z] (2 : Fin 4)) w h

private theorem eval_smul2 (W : CovariantFour V) (u v w z : V) (r : ℝ) :
    W.eval u v (r • w) z = r * W.eval u v w z := by
  simpa only [eval_slot2,smul_eq_mul] using map_smul (W.toLinearMap ![u,v,w,z] (2 : Fin 4)) r w

theorem eval_slot3 (W : CovariantFour V) (u v w z x : V) :
    W.toLinearMap ![u,v,w,z] (3 : Fin 4) x = W.eval u v w x := by
  change W (Function.update ![u,v,w,z] 3 x) = W ![u,v,w,x]
  congr 1
  funext i
  fin_cases i <;> simp



end Tensor
end TruthMines.Core.Geometry.Lorentzian.CovariantFour

namespace TruthMines.Core.Geometry.Lorentzian.BelRobinson
open CovariantFour
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {p : M}
local notation "V" => TangentSpace I p
private def fdec : DecidableEq (Fin 4) := inferInstance
def asFour (g : LorentzianMetric I M) (W : CovariantFour V) : CovariantFour V where
  toFun m := belRobinson g W (m 0) (m 1) (m 2) (m 3)
  map_update_add' m i x y := by
    rename_i dec
    obtain rfl := Subsingleton.elim dec fdec
    fin_cases i <;> simp [Function.update,belRobinson,traceContraction,eval_add0,eval_add2,
      add_mul,mul_add,Finset.sum_add_distrib] <;> ring
  map_update_smul' m i r x := by
    rename_i dec
    obtain rfl := Subsingleton.elim dec fdec
    have insideL (a b : ℝ) : (r*a)*b = r*(a*b) := mul_assoc _ _ _
    have insideR (a b : ℝ) : a*(r*b) = r*(a*b) := mul_left_comm _ _ _
    have pull (raise : Module.Dual ℝ V → V) (f : V → V → ℝ) :
        traceContraction raise (fun a b => r*f a b) = r*traceContraction raise f := by
      simp only [traceContraction,Finset.mul_sum]
    fin_cases i <;> simp [Function.update,belRobinson,eval_smul0,eval_smul2,
      smul_eq_mul,insideL,insideR,pull] <;> ring

/-- Evaluating the bundle is literally the original five-term physical formula. -/
@[simp] theorem asFour_eval (g : LorentzianMetric I M) (W : CovariantFour V) (u v w z : V) :
    (asFour g W).eval u v w z = belRobinson g W u v w z := rfl
end TruthMines.Core.Geometry.Lorentzian.BelRobinson
