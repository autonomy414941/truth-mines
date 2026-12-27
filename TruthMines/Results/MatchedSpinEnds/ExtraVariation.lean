module

public import TruthMines.Results.MatchedSpinEnds.Directions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The commutator has no linear response to any extra argument in the principal entry. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {m n : ℕ} {A : Law m n} {g : Action m n}

lemma forbidden (x a : ℂ) (ha : a = -1 ∨ a = I) (h : x = a*x) : x = 0 := by
  apply scalar_cancel _ h
  rcases ha with rfl | rfl <;> intro e <;> have he := congrArg re e <;> norm_num at he

lemma Natural.at_origin (h : Natural A g) (u : ℝ) (b : Bool) (j : Ix) :
    A b 3 j (value (scalar m n u)) = 0 ∧ A b j 0 (value (scalar m n u)) = 0 := by
  cases b
  · have e i k := h.turn₁ false i k (value (scalar m n u))
    simp only [← Rotation.acts, Rotation.scalar_fixed] at e
    refine ⟨forbidden _ _ ?_ (e 3 j), forbidden _ _ ?_ (e j 0)⟩ <;>
      fin_cases j <;> simp [first]
  · have e i k := h.turn₂ true i k (value (scalar m n u))
    simp only [← Rotation.acts, Rotation.scalar_fixed] at e
    refine ⟨forbidden _ _ ?_ (e 3 j), forbidden _ _ ?_ (e j 0)⟩ <;>
      fin_cases j <;> simp [second]

lemma Natural.extra_linear (h : Natural A g) (u : ℝ) (z : Slots m) :
    fderiv ℝ (correction A 0) (scalar m n u) (middle n (z,0)) = 0 := by
  let p := scalar m n u
  let v := middle n (z,0)
  have hd b i j := scalar_along ((h.regular b i j).differentiable (by decide))
    (value p) (value v)
  let F (b : Bool) (i j : Ix) (t : ℝ) := A b i j (value p + t • value v)
  have hh (b c : Bool) (j : Ix) :
      HasDerivAt (fun t => F b 3 j t * F c j 0 t) 0 0 := by
    simpa [F, p, (h.at_origin u b j).1, (h.at_origin u c j).2]
      using (hd b 3 j).fun_mul (hd c j 0)
  have hs j := (hh false true j).fun_sub (hh true false j)
  have hv (i : Ix) (t : ℝ) : velocity (p + t • v) i = 0 := by
    simp [p, v, scalar, middle, velocity]
  have he (t : ℝ) : value (p + t • v) = value p + t • value v := by
    ext <;> simp [value, p, v, middle, scalar]
  have hb := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hs i)
  apply (scalar_along ((h.smooth 0).differentiable (by decide)) p v).unique
  simpa [correction, du, dv, F, hv, he] using! hb

end TruthMines.Results.MatchedSpinEnds
