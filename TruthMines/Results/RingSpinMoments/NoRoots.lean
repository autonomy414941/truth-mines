module

public import TruthMines.Results.RingSpinMoments.Statement.Radial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Reduction of a root-free denominator using the fundamental theorem of algebra. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


lemma constant_of_no_roots {p : ℂ[X]} (h : ∀ x, p.eval x ≠ 0) :
    ∃ k : ℂ, k ≠ 0 ∧ p = C k := by
  have hn : p.natDegree = 0 := by
    by_contra hh
    have hp : p ≠ 0 := by intro e; simp [e] at hh
    have hd : 0 < p.degree := by
      rw [degree_eq_natDegree hp]
      exact_mod_cast Nat.pos_of_ne_zero hh
    obtain ⟨x,hx⟩ := Complex.exists_root hd
    exact h x hx
  have he := eq_C_of_natDegree_eq_zero hn
  refine ⟨p.coeff 0, ?_, he⟩
  simpa using (show eval 0 (C (p.coeff 0)) ≠ 0 from he ▸ h 0)

end TruthMines.Results.RingSpinMoments
