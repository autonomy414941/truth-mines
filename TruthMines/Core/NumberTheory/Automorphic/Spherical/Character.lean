/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LaurentEvaluation
public import TruthMines.Core.NumberTheory.Automorphic.SatakeEulerUniqueness
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval

/-!
# Characters of the symmetric Laurent algebra
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open scoped BigOperators Classical Polynomial

noncomputable section

private theorem uniformLaurent_natPow (n m : ℕ) :
    uniformLaurent n (m : ℤ) = uniformLaurent n 1 ^ m := by
  induction m with
  | zero => exact uniformLaurent_zero n
  | succ m ih => rw [Nat.cast_succ, uniformLaurent_add, ih, pow_succ]

theorem symmetricLaurent_ext_esymm {D : Type*} [Semiring D] [Algebra ℂ D]
    {n : ℕ} (A B : SymmetricLaurent (n + 1) →ₐ[ℂ] D)
    (h : ∀ i : Fin (n + 1), A (elementaryLaurent (n + 1) (i.val + 1)) =
      B (elementaryLaurent (n + 1) (i.val + 1))) : A = B := by
  let E : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ]
      MvPolynomial.symmetricSubalgebra (Fin (n + 1)) ℂ :=
    MvPolynomial.esymmAlgEquiv (σ := Fin (n + 1)) ℂ (by simp)
  have hE (i : Fin (n + 1)) : symmetricPolynomialToLaurent (n + 1) (E (MvPolynomial.X i)) =
      elementaryLaurent (n + 1) (i.val + 1) := by
    unfold elementaryLaurent
    congr 1
    apply E.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    exact (MvPolynomial.esymmAlgEquiv_symm_apply ..).symm
  let J := (symmetricPolynomialToLaurent (n + 1)).comp E.toAlgHom
  have hpoly : A.comp J = B.comp J := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [J, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hE]
    exact h i
  have hOrd (p : MvPolynomial.symmetricSubalgebra (Fin (n + 1)) ℂ) :
      A (symmetricPolynomialToLaurent (n + 1) p) =
        B (symmetricPolynomialToLaurent (n + 1) p) := by
    obtain ⟨q, rfl⟩ := E.surjective p
    exact congrArg (fun F : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] D => F q) hpoly
  have hcentral : A (uniformLaurent (n + 1) 1) = B (uniformLaurent (n + 1) 1) := by
    rw [← elementaryLaurent_top]
    exact h (Fin.last n)
  have hpowers (m : ℕ) : A (uniformLaurent (n + 1) (m : ℤ)) =
      B (uniformLaurent (n + 1) (m : ℤ)) := by
    rw [uniformLaurent_natPow, map_pow, map_pow, hcentral]
  ext f : 1
  obtain ⟨m, p, hp⟩ := symmetricLaurent_clear f
  have he : A (uniformLaurent (n + 1) (m : ℤ)) * A f =
      A (uniformLaurent (n + 1) (m : ℤ)) * B f := by
    rw [← map_mul, ← hp, hOrd p, hp, map_mul, hpowers]
  have hu : A (uniformLaurent (n + 1) (-(m : ℤ))) *
      A (uniformLaurent (n + 1) (m : ℤ)) = 1 := by
    rw [← map_mul, ← uniformLaurent_add, neg_add_cancel, uniformLaurent_zero, map_one]
  have hh := congrArg (A (uniformLaurent (n + 1) (-(m : ℤ))) * ·) he
  simpa only [← mul_assoc, hu, one_mul] using hh

private theorem eval_unitdet_ne_zero {n : ℕ} (χ : SymmetricLaurent n →ₐ[ℂ] ℂ) :
    χ (elementaryLaurent n n) ≠ 0 := by
  intro h
  have hm : χ (uniformLaurent n 1) * χ (uniformLaurent n (-1)) = 1 := by
    rw [← map_mul, ← uniformLaurent_add, add_neg_cancel, uniformLaurent_zero, map_one]
  rw [elementaryLaurent_top] at h
  simp [h] at hm

private def monicForCharacter {n : ℕ} (χ : SymmetricLaurent n →ₐ[ℂ] ℂ) : ℂ[X] :=
  Polynomial.X ^ n + ∑ j : Fin n,
    Polynomial.monomial j.val ((-1 : ℂ) ^ (n - j.val) * χ (elementaryLaurent n (n - j.val)))

private theorem monicForCharacter_coeff_lt {n : ℕ} (χ : SymmetricLaurent n →ₐ[ℂ] ℂ)
    (j : Fin n) :
    (monicForCharacter χ).coeff j.val =
      (-1 : ℂ) ^ (n - j.val) * χ (elementaryLaurent n (n - j.val)) := by
  classical
  rw [monicForCharacter, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right (ne_of_lt j.isLt), zero_add]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    have hij : i.val ≠ j.val := fun h => hi (Fin.ext h)
    simp [hij]
  · simp

private theorem monicForCharacter_coeff_ge {n : ℕ} (χ : SymmetricLaurent n →ₐ[ℂ] ℂ)
    (k : ℕ) (hk : n ≤ k) :
    (monicForCharacter χ).coeff k = if k = n then 1 else 0 := by
  rw [monicForCharacter, Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have hzero : (∑ j : Fin n,
      Polynomial.monomial j.val ((-1 : ℂ) ^ (n - j.val) * χ (elementaryLaurent n (n - j.val)))).coeff k =
      0 := by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val < k := lt_of_lt_of_le j.isLt hk
    simp [ne_of_lt hj]
  rw [hzero, add_zero]

private theorem monicForCharacter_natDegree {n : ℕ} (χ : SymmetricLaurent n →ₐ[ℂ] ℂ) :
    (monicForCharacter χ).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k h => by
      rw [monicForCharacter_coeff_ge χ k h.le, ite_eq_right (ne_of_gt h)]
  · rw [monicForCharacter_coeff_ge χ n le_rfl, ite_eq_left rfl]
    exact one_ne_zero

/-- Any complex character of the genuine symmetric Laurent algebra is
evaluation at nonzero complex inducing values, counted with multiplicity. -/
theorem exists_evaluation_of_laurent_character {n : ℕ} (χ : SymmetricLaurent (n + 1) →ₐ[ℂ] ℂ) :
    ∃ α : Fin (n + 1) → ℂˣ, χ = evaluateSymmetricLaurent α := by
  classical
  let P := monicForCharacter χ
  have hdeg : P.natDegree = n + 1 := monicForCharacter_natDegree χ
  have hmon : P.Monic := by
    unfold Polynomial.Monic Polynomial.leadingCoeff
    rw [hdeg, monicForCharacter_coeff_ge χ _ le_rfl, ite_eq_left rfl]
  have hp0 : P ≠ 0 := hmon.ne_zero
  have hc0 : P.coeff 0 ≠ 0 := by
    change (monicForCharacter χ).coeff ((0 : Fin (n + 1)).val) ≠ 0
    rw [monicForCharacter_coeff_lt χ (0 : Fin (n + 1))]
    simpa only [Fin.val_zero, Nat.sub_zero] using
      mul_ne_zero (pow_ne_zero (n + 1) (neg_ne_zero.mpr one_ne_zero)) (eval_unitdet_ne_zero χ)
  have hsplit : P.Splits := IsAlgClosed.splits _
  have hcard : P.roots.card = n + 1 := hsplit.natDegree_eq_card_roots.symm.trans hdeg
  let E : Fin (n + 1) ≃ P.roots.ToType :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Multiset.card_coe, hcard])
  let α (i : Fin (n + 1)) : ℂˣ := Units.mk0 (E i : ℂ) (by
    have hm : (E i : ℂ) ∈ P.roots := Multiset.coe_mem
    intro hzero
    rw [hzero, Polynomial.mem_roots hp0, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hm
    exact hc0 hm)
  have hr : (Finset.univ : Finset (Fin (n + 1))).val.map (fun i => (α i : ℂ)) = P.roots := by
    change Finset.univ.val.map ((fun x : P.roots.ToType => (x : ℂ)) ∘ E) = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]
  refine ⟨α, symmetricLaurent_ext_esymm _ _ ?_⟩
  intro i
  let j : Fin (n + 1) := ⟨n + 1 - (i.val + 1), by have := i.isLt; omega⟩
  have hj : n + 1 - j.val = i.val + 1 := by dsimp [j]; have := i.isLt; omega
  have hcoeff : P.coeff j.val = (-1 : ℂ) ^ (i.val + 1) * χ (elementaryLaurent (n + 1) (i.val + 1)) := by
    rw [monicForCharacter_coeff_lt χ j, hj]
  have hV := Polynomial.coeff_eq_esymm_roots_of_card hsplit.natDegree_eq_card_roots.symm
    (show j.val ≤ P.natDegree by rw [hdeg]; exact j.isLt.le)
  rw [hdeg, hj, hmon.leadingCoeff, one_mul, hcoeff] at hV
  apply (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0)) hV).trans
  change P.roots.esymm (i.val + 1) = evaluateLaurent α
    (polynomialToLaurent _ (MvPolynomial.esymm _ _ _))
  rw [evaluateLaurent_polynomial, MvPolynomial.aeval_esymm_eq_multiset_esymm, hr]


/-- The full Laurent evaluation remembers exactly the existing multiset of
unramified values, with multiplicities and no choice of ordering. -/
theorem evaluateSymmetricLaurent_eq_iff_parameter {n : ℕ} (α β : Fin (n + 1) → ℂˣ) :
    evaluateSymmetricLaurent α = evaluateSymmetricLaurent β ↔
      SatakeParameter.ofInducingValues α = SatakeParameter.ofInducingValues β := by
  constructor
  · intro h
    apply SatakeParameter.eulerPolynomial_inj.mp
    apply Polynomial.ext
    intro r
    have hh := congrArg (fun f : SymmetricLaurent (n + 1) →ₐ[ℂ] ℂ =>
      f (elementaryLaurent (n + 1) r)) h
    rw [evaluateSymmetricLaurent_elementary, evaluateSymmetricLaurent_elementary] at hh
    unfold minusculeEulerCoefficient at hh
    exact mul_left_cancel₀
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0)) hh
  · intro h
    apply symmetricLaurent_ext_esymm
    intro i
    rw [evaluateSymmetricLaurent_elementary, evaluateSymmetricLaurent_elementary]
    unfold minusculeEulerCoefficient
    rw [h]

/-- Enumerate a Satake multiset with its full multiplicity. -/
theorem exists_inducing_values (n : ℕ) (a : SatakeParameter n) :
    ∃ α : Fin n → ℂˣ, SatakeParameter.ofInducingValues α = a := by
  rcases a with ⟨m, hm⟩
  obtain ⟨l, rfl⟩ := Quotient.exists_rep m
  change l.length = n at hm
  subst n
  refine ⟨l.get, Subtype.ext ?_⟩
  exact congrArg (fun l : List ℂˣ => (l : Multiset ℂˣ)) (List.ofFn_get l)

/-- The existing unordered Satake parameters give the characters of the
symmetric Laurent algebra without retaining any choice of indexing. -/
def parameterCharacter {n : ℕ} (a : SatakeParameter (n + 1)) :
    SymmetricLaurent (n + 1) →ₐ[ℂ] ℂ :=
  evaluateSymmetricLaurent (Classical.choose (exists_inducing_values (n + 1) a))

theorem parameterCharacter_ofInducingValues {n : ℕ} (α : Fin (n + 1) → ℂˣ) :
    parameterCharacter (SatakeParameter.ofInducingValues α) = evaluateSymmetricLaurent α := by
  unfold parameterCharacter
  exact (evaluateSymmetricLaurent_eq_iff_parameter _ _).mpr
    (Classical.choose_spec (exists_inducing_values (n + 1) (SatakeParameter.ofInducingValues α)))

/-- Weyl-invariant Laurent characters are parametrized by unordered
tuples of nonzero complex numbers, using the existing Satake type. -/
def parameterCharacterEquiv (n : ℕ) : SatakeParameter (n + 1) ≃
    (SymmetricLaurent (n + 1) →ₐ[ℂ] ℂ) :=
  Equiv.ofBijective parameterCharacter ⟨fun a b hab => by
    unfold parameterCharacter at hab
    exact (Classical.choose_spec (exists_inducing_values (n + 1) a)).symm.trans
      (((evaluateSymmetricLaurent_eq_iff_parameter _ _).mp hab).trans
        (Classical.choose_spec (exists_inducing_values (n + 1) b))),
    fun χ => by
      obtain ⟨α, hα⟩ := exists_evaluation_of_laurent_character χ
      exact ⟨SatakeParameter.ofInducingValues α,
        (parameterCharacter_ofInducingValues α).trans hα.symm⟩⟩

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
