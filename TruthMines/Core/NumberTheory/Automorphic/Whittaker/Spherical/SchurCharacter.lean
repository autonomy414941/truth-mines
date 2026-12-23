module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.SchurTriangular

/-!
# Uniqueness of the Schur shape from the triangular recurrence
-/

@[expose] public section

open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {n : ℕ} (x : Fin n → ℂ)

abbrev StripSet (r : ℕ) := {I : Finset (Fin n) // I.card = r}

theorem eval_elemPoly (r : ℕ) :
    MvPolynomial.eval x (elemPoly (n := n) r) =
      ∑ I : StripSet (n := n) r, ∏ i ∈ I.val, x i := by
  simp [elemPoly]

/-- Triangular vertical-strip identities recover the genuine recursively
evaluated Schur polynomial without dividing pointwise. -/
theorem eq_eval_schurTriangular_of_pieri (F : (Fin n → ℕ) → ℂ)
    (hzero : ∀ s, ¬ Antitone s → F s = 0)
    (hP : ∀ s, Antitone s → ∀ J : Finset (Fin n),
      MvPolynomial.eval x (elemPoly J.card) * F s =
        ∑ I : StripSet (n := n) J.card, F (addStrip s I.val))
    (s : Partition n) :
    F s.val = F 0 * MvPolynomial.eval x (schurTriangular s) := by
  classical
  refine (measure (fun p : Partition n => shapeRank p.val)).wf.induction
    (C := fun t => F t.val = F 0 * MvPolynomial.eval x (schurTriangular t)) s ?_
  intro s ih
  by_cases h0 : s.val = 0
  · rw [schurTriangular,dite_eq_left h0,h0,map_one,mul_one]
  let p : Partition n := ⟨peel s.val,antitone_peel s.property⟩
  let J := rows s.val
  let T := StripSet (n := n) J.card
  let I₀ : T := ⟨J,rfl⟩
  let altTerm (I : T) : ℂ :=
    if I.val ≠ J ∧ Antitone (addStrip p.val I.val) then F (addStrip p.val I.val) else 0
  let altP (I : T) : MvPolynomial (Fin n) ℂ :=
    if hI : I.val ≠ J ∧ Antitone (addStrip p.val I.val)
    then schurTriangular ⟨addStrip p.val I.val,hI.2⟩ else 0
  have hp : F p.val = F 0 * MvPolynomial.eval x (schurTriangular p) :=
    ih p (rank_peel_lt s.val h0)
  have hsum : (∑ I : T, F (addStrip p.val I.val)) = F s.val + ∑ I : T, altTerm I := by
    have hsplit (I : T) : F (addStrip p.val I.val) =
        (if I = I₀ then F s.val else 0) + altTerm I := by
      by_cases hI : I = I₀
      · subst I
        have hs : addStrip p.val I₀.val = s.val := addStrip_peel_self s.val
        simp [altTerm,hs,I₀]
      · have hIne : I.val ≠ J := fun h => hI (Subtype.ext h)
        by_cases hk : Antitone (addStrip p.val I.val)
        · simp [hI,altTerm,hIne,hk]
        · simp [hI,altTerm,hIne,hk,hzero _ hk]
    simp only [hsplit,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single I₀]
    · simp
    · intro I _ hI
      simp [hI]
    · simp
  have hAE : (∑ I : T, altTerm I) = F 0 * MvPolynomial.eval x (∑ I : T, altP I) := by
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hI : I.val ≠ J ∧ Antitone (addStrip p.val I.val)
    · let s' : Partition n := ⟨addStrip p.val I.val,hI.2⟩
      have hrank : shapeRank s'.val < shapeRank s.val :=
        rank_addStrip_peel_lt s.val s.property I.val I.property hI.1
      simpa only [altP,altTerm,dite_eq_left hI,ite_eq_left hI] using (ih s' hrank)
    · simp only [altP,altTerm,dite_eq_right hI,ite_eq_right hI,map_zero,mul_zero]
  have hPp := hP p.val p.property J
  rw [hsum] at hPp
  calc
    F s.val = MvPolynomial.eval x (elemPoly J.card) * F p.val - ∑ I : T, altTerm I := by
      linear_combination -hPp
    _ = _ := by
      have hdef : schurTriangular s = elemPoly J.card*schurTriangular p - ∑ I : T, altP I := by
        rw [schurTriangular,dite_eq_right h0]
      rw [hp,hAE,hdef]
      rw [map_sub,map_mul]
      ring

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
