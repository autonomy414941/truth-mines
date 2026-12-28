module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic.Positivity

/-!
# A uniform bound from a Cartesian product in a hypersurface

Schwartz–Zippel bounds the size of a finite set of rationals if its
Cartesian power lies in a fixed proper hypersurface. The index type
can be any finite type, including Bool and Fin k.
-/

open Finset
open scoped Classical

namespace RationalTwists

public section

variable {ι : Type} [Fintype ι]

theorem cartesian_bound {P : MvPolynomial ι ℚ} (hP : P ≠ 0) (s : Finset ℚ)
    (h : ∀ x : ι → ℚ, (∀ i, x i ∈ s) → MvPolynomial.aeval x P = 0) :
    #s ≤ P.totalDegree := by
  let e := Fintype.equivFin ι
  let Q := MvPolynomial.rename e P
  have hQ : Q ≠ 0 := (MvPolynomial.rename_injective _ e.injective).ne hP |>.trans_eq (map_zero _)
  let t := Fintype.piFinset (fun _ : Fin (Fintype.card ι) => s)
  have he : t.filter (fun f => MvPolynomial.eval f Q = 0) = t := by
    apply filter_true_of_mem
    intro f hf
    have hu := Fintype.mem_piFinset.mp hf
    have hz := h (f ∘ e) (fun i => hu (e i))
    rw [MvPolynomial.aeval_eq_eval] at hz
    rw [show Q = _ from rfl,MvPolynomial.eval_rename]
    exact hz
  rcases Nat.eq_zero_or_pos #s with h₀|hs
  · rw [h₀]; exact Nat.zero_le _
  have hz := MvPolynomial.schwartz_zippel_totalDegree hQ s
  rw [he,show #t = #s ^ Fintype.card ι from Fintype.card_piFinset_const s _,
    Nat.cast_pow,div_self (by positivity),le_div_iff₀ (by positivity),one_mul] at hz
  exact (show #s ≤ Q.totalDegree by exact_mod_cast hz).trans (MvPolynomial.totalDegree_rename_le _ _)

end

end RationalTwists
