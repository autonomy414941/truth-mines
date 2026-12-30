module

public import TruthMines.Results.JacobianConsecutive.Bands


/-!
# Splitting a finite support between two weight bounds
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v w o k : ℤ} {F : LaurentPolyY K}

theorem coeff_absent {d i : ℤ} {j : ℕ} (h : Bound r s d F)
    (h' : d < r*i+s*j) : F.coeff (i,j) = 0 := by
  by_contra hn
  exact h'.not_ge (h _ (Finsupp.mem_support_iff.mpr hn))

theorem split_limits (h : Bound r s w F)
    (hu : ∀ p ∈ F.coeff.support, w-k < weight r s p → weight u v p ≤ o) :
    ∃ G H, F = G+H ∧ Bound r s w G ∧ Bound u v o G ∧ Bound r s (w-k) H := by
  classical
  let f := fun p : ℤ × ℕ => monom p.1 p.2 (F.coeff p)
  let S := F.coeff.support
  refine ⟨∑ p ∈ S.filter (fun p => w-k < weight r s p), f p,
    ∑ p ∈ S.filter (fun p => ¬ w-k < weight r s p), f p,?_,?_,?_,?_⟩
  · rw [Finset.sum_filter_add_sum_filter_not]
    exact eq_sum_support _
  · apply limit_sum
    intro p hp
    exact (bound_monom _ _ _ _ _).weaken (h _ (Finset.mem_filter.mp hp).1)
  · apply limit_sum
    intro p hp
    obtain ⟨hp,hh⟩ := Finset.mem_filter.mp hp
    exact (bound_monom _ _ _ _ _).weaken (hu p hp hh)
  apply limit_sum
  intro p hp
  exact (bound_monom _ _ _ _ _).weaken (le_of_not_gt (Finset.mem_filter.mp hp).2)

theorem Band.split {N : ℤ} (h : Band r s u v w o k N F) :
    ∃ G H, F = G+H ∧ Bound r s w G ∧ Bound u v o G ∧ Bound r s (w-k) H :=
  split_limits h.bound fun p hp hh =>
    (h.cut p hp hh.le).resolve_right fun q => hh.ne q.1.symm

theorem face_add_of_lower {i a : ℤ} {G H : LaurentPolyY K}
    (he : F = G+H) (hh : Bound r s i H) (hi : i < a) :
    face r s a F = face r s a G := by rw [he,face_add,hh.face_zero hi,add_zero]

theorem coeff_top_dy (p : Polynomial K) (j : ℕ) :
    (p.derivative * Polynomial.X).coeff j = (j:K)*p.coeff j := by
  cases j with
  | zero => simp
  | succ j => rw [Polynomial.coeff_mul_X,Polynomial.coeff_derivative,mul_comm,Nat.cast_succ]

end
end TruthMines.JacobianConsecutive
