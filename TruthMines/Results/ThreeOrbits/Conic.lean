module

public import TruthMines.Results.ThreeOrbits.Symmetry

/-!
# A splitting fibre cannot follow a fractional linear graph

For two distinct inverse images x and z under the cubic, the relation
is x²+xz+z² = 3. Completing the square gives a discriminant with a
simple zero at 2. A fractional linear graph contained in this conic
would make the numerator and denominator both vanish there.
-/

@[expose] public section

open Polynomial Finset
open scoped Classical

noncomputable section

namespace ThreeOrbits

def obstruction (M : Mobius) : K[X] :=
  (2*M.top+X*M.bot)^2 + 3*(X^2-4)*M.bot^2

lemma obstruction_ne (M : Mobius) : obstruction M ≠ 0 := by
  intro h
  have he := congrArg (eval (2:K)) h
  have hd := congrArg (fun p : K[X] => eval (2:K) (derivative p)) h
  norm_num [obstruction] at he
  norm_num [obstruction,derivative_mul,derivative_pow,he] at hd
  norm_num [Mobius.top,Mobius.bot] at he hd
  exact M.den_ne (x := 2) (z := -1) (by unfold Mobius.sends; linear_combination he/2) hd

lemma obstruction_vanish {M : Mobius} {x z : ℚ} (hs : M.sends x z)
    (h : x^2+x*z+z^2 = 3) : (obstruction M).IsRoot (x:K) := by
  have hh := congrArg (algebraMap ℚ K) h
  rw [map_add,map_add,map_pow,map_mul,map_pow,map_ofNat] at hh
  have hc : (x:K)^2+(x:K)*(z:K)+(z:K)^2 = 3 := hh
  simp only [IsRoot.def,obstruction,Mobius.top,Mobius.bot,eval_add,eval_sub,eval_pow,
    eval_mul,eval_C,eval_X,eval_ofNat]
  rw [show M.a*x+M.b = _ from hs]
  linear_combination 4*(M.c*x+M.d)^2*hc

/-- All rational first coordinates on the conic for which a branch
symmetry can reach the second coordinate. -/
def bad (F : ℤ[X]) : Set ℚ := {x | ∃ z : ℚ, related F x z ∧ x^2+x*z+z^2 = 3}

lemma bad_finite {F : ℤ[X]} (hf : (overQ F).Separable) (hd : 3 ≤ F.natDegree) :
    (bad F).Finite := by
  let T (e : Roots F → Option (Roots F)) := {x : ℚ | ∃ (M : Mobius) (z : ℚ),
    acts M e ∧ M.sends x z ∧ x^2+x*z+z^2 = 3}
  have ht (e : Roots F → Option (Roots F)) : (T e).Finite := by
    by_cases h : ∃ M : Mobius, acts M e
    · obtain ⟨M,hm⟩ := h
      apply ((finite_setOfPred_isRoot (obstruction_ne M)).preimage
        (Rat.cast_injective (α := K)).injOn).subset
      rintro x ⟨N,z,hn,hs,h⟩
      exact obstruction_vanish (same_action hf hd hm hn hs) h
    apply Set.finite_empty.subset
    rintro x ⟨N,z,hn,_⟩
    exact (h ⟨N,hn⟩).elim
  apply (Set.finite_iUnion ht).subset
  rintro x ⟨z,⟨M,hp,hs⟩,h⟩
  obtain ⟨e,he⟩ := action_exists hp
  exact Set.mem_iUnion.mpr ⟨e,M,z,he,hs,h⟩

end ThreeOrbits
