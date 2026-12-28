module

public import TruthMines.Results.SquarefreeBoxes.Direction

/-! # Integral changes of direction and their leading coefficients -/

@[expose] public section

open Finset MvPolynomial
noncomputable section
namespace SquarefreeBoxes

variable {α τ : Type} {R : Type} [CommRing R]

def shift (w : τ → R) : Option τ → MvPolynomial (Option τ) R
  | none => X none
  | some i => X (some i) + C (w i) * X none

lemma unshift (w : τ → R) (F : MvPolynomial (Option τ) R) :
    aeval (shift (-w)) (aeval (shift w) F) = F := by
  have he : (aeval (shift (-w))).comp (aeval (shift w)) = AlgHom.id R _ := by
    ext i
    cases i <;> simp [shift]
  exact DFunLike.congr_fun he F

def shear (v : τ → ℕ) (R : Type) [CommRing R] :
    MvPolynomial (Option τ) R ≃ₐ[R] MvPolynomial (Option τ) R where
  __ := aeval (shift (-(fun i => (v i : R))))
  invFun := aeval (shift (fun i => (v i : R)))
  left_inv F := by simpa using unshift (-(fun i => (v i : R))) F
  right_inv F := unshift (fun i => (v i : R)) F

lemma degree_shear (v : τ → ℕ) (F : MvPolynomial (Option τ) ℤ) :
    (shear v ℤ F).totalDegree ≤ F.totalDegree := by
  let g := shift (-(fun i => (v i : ℤ)))
  have hg (i) : (g i).totalDegree ≤ 1 := by
    cases i with
    | none => exact (totalDegree_X _).le
    | some i =>
      refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])
  change (aeval g F).totalDegree ≤ _
  conv_lhs => rw [F.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hm))
  exact sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (hg i)).trans (Nat.mul_one _).le)

def line (u : α → ℤ) := MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ)
    (fun i => Polynomial.C (u i) * Polynomial.X)

lemma line_coeff (F : MvPolynomial α ℤ) (u : α → ℤ) (d : ℕ) :
    (line u F).coeff d = eval u (homogeneousComponent d F) := by
  rw [homogeneousComponent_apply, map_sum, sum_filter]
  conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro m hm
  rw [line, eval₂Hom_monomial, eval_monomial]
  simp only [Finsupp.prod, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← Finsupp.degree_apply,
    ← map_pow, ← map_prod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, eq_comm]

def flat (v : τ → ℕ) (F : MvPolynomial (Option τ) ℤ) : Poly τ :=
  optionEquivLeft ℤ τ (shear v ℤ F)

lemma line_flat (v : τ → ℕ) (F : MvPolynomial (Option τ) ℤ) :
    (flat v F).map (eval fun _ => 0) = line (direction v) F := by
  change Polynomial.map _ (optionEquivLeft ℤ τ (aeval (shift (-(fun i => (v i : ℤ)))) F)) = _
  induction F using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, hp, map_mul]
    cases i <;> simp [line, shift, direction]

lemma flat_constant {F : MvPolynomial (Option τ) ℤ} {v : τ → ℕ}
    (h : eval (direction v) (homogeneousComponent F.totalDegree F) ≠ 0) :
    ∃ i : ℕ, ∃ a : ℤ, a ≠ 0 ∧ (flat v F).coeff i = C a := by
  rw [← line_coeff, ← line_flat, Polynomial.coeff_map] at h
  have hn : F.totalDegree ≤ (flat v F).natDegree := by
    by_contra! hlt
    exact h (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero])
  rw [flat, natDegree_optionEquivLeft] at hn
  have hl := totalDegree_coeff_optionEquivLeft_add_le ℤ τ (shear v ℤ F) F.totalDegree
    (hn.trans (degreeOf_le_totalDegree _ _))
  have hz : ((flat v F).coeff F.totalDegree).totalDegree = 0 := by
    unfold flat
    have := degree_shear v F
    omega
  have hc := totalDegree_eq_zero_iff_eq_C.mp hz
  refine ⟨_, _, ?_, hc⟩
  rw [hc, eval_C] at h
  exact h

end SquarefreeBoxes
