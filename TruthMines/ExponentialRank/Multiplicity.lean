import TruthMines.ExponentialRank.Taylor

/-! A multiplicity form of grid interpolation. Choose a low-order nonzero
Taylor coefficient in the leading coefficient polynomial, then in the
remaining univariate polynomial. -/

namespace TruthMines.ExponentialRank
open Finset MvPolynomial
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

def shift (c : Fin n → F) : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F :=
  eval₂Hom C (fun i => X i + C (c i))

@[simp] theorem shift_X (c : Fin n → F) (i : Fin n) : shift c (X i) = X i + C (c i) := by
  simp [shift]

@[simp] theorem shift_C (c : Fin n → F) (a : F) : shift c (C a) = C a := by
  simp [shift]

theorem split_shift (c : Fin n → F) (a : F) (p : MvPolynomial (Fin (n+1)) F) :
    finSuccEquiv F n (shift (Fin.cons a c) p) =
      Polynomial.taylor (C a) ((finSuccEquiv F n p).map (shift c)) := by
  have hc : ∀ b : F, finSuccEquiv F n (C b) = Polynomial.C (C b) :=
    fun b => by simp [finSuccEquiv_apply]
  induction p using MvPolynomial.induction_on with
  | C b => simp [hc]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, Polynomial.map_mul, Polynomial.taylor_mul]
    cases i using Fin.cases <;> simp [hc, finSuccEquiv_X_zero, finSuccEquiv_X_succ]

theorem low_shift [Fintype F] {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) :
    ∃ (c : Fin n → F) (m : Fin n →₀ ℕ),
      Fintype.card F * Finsupp.degree m ≤ p.totalDegree ∧ (shift c p).coeff m ≠ 0 := by
  induction n with
  | zero =>
    have he : shift 0 p = p := by
      clear hp
      induction p using MvPolynomial.induction_on with
      | C => simp
      | add _ _ h₁ h₂ => simp [h₁,h₂]
      | mul_X _ i => exact Fin.elim0 i
    obtain ⟨m, hm⟩ := support_nonempty.mpr hp
    refine ⟨0,m,by simp [Finsupp.degree_eq_sum], ?_⟩
    rw [he]
    exact mem_support_iff.mp hm
  | succ n ih =>
    let f := finSuccEquiv F n p
    have hf : f ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp
    have hlead : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
    obtain ⟨c,m,hdeg,hm⟩ := ih hlead
    let g := f.map (shift c)
    have hne : project g m ≠ 0 := by
      intro h
      rw [← Polynomial.coeff_map, ← project_coeff, h] at hm
      simp at hm
    obtain ⟨a,i,hi,ha⟩ := low_taylor hne
    refine ⟨Fin.cons a c, m.cons i, ?_, ?_⟩
    · have h₁ := hi.trans ((degree_project g m).trans (show g.natDegree ≤ f.natDegree from Polynomial.natDegree_map_le))
      have h₂ := totalDegree_coeff_finSuccEquiv_add_le p _ hlead
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero]
      simp only [Finsupp.cons_succ, ← Finsupp.degree_eq_sum, Nat.mul_add]
      exact (add_le_add h₁ hdeg).trans ((Nat.add_comm _ _).le.trans h₂)
    · rw [← finSuccEquiv_coeff_coeff, split_shift]
      rw [project_taylor] at ha
      exact ha

end
end TruthMines.ExponentialRank
