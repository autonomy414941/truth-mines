/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LaurentCoordinates
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LaurentSymmetry

/-!
# Elementary symmetric coordinates for the actual Laurent invariants

Clearing a common denominator reduces both injectivity and surjectivity to
Mathlib's ordinary fundamental theorem of symmetric polynomials.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open scoped BigOperators Classical

noncomputable section

def elementaryLaurent (n k : ℕ) : SymmetricLaurent n :=
  symmetricPolynomialToLaurent n
    ⟨MvPolynomial.esymm (Fin n) ℂ k,MvPolynomial.esymm_isSymmetric (Fin n) ℂ k⟩

theorem polynomialToLaurent_X {n : ℕ} (i : Fin n) :
    polynomialToLaurent n (MvPolynomial.X i) =
      AddMonoidAlgebra.single (Pi.single i (1:ℤ) : Fin n → ℤ) (1:ℂ) := by
  change AddMonoidAlgebra.mapDomain (natTorusExponents n)
    (AddMonoidAlgebra.single (Finsupp.single i 1) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  funext j
  change ((Finsupp.single i 1 : Fin n →₀ ℕ) j : ℤ) = (Pi.single i 1 : Fin n → ℤ) j
  by_cases h : j = i
  · subst j; simp
  · rw [Finsupp.single_eq_of_ne h,Pi.single_eq_of_ne h]
    norm_num

private theorem prod_single_torus {n : ℕ} (S : Finset (Fin n)) :
    (∏ i ∈ S, AddMonoidAlgebra.single (Pi.single i (1:ℤ) : Fin n → ℤ) (1:ℂ)) =
      AddMonoidAlgebra.single (∑ i ∈ S, (Pi.single i 1 : Fin n → ℤ)) 1 := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,AddMonoidAlgebra.single_mul_single,one_mul]

theorem elementaryLaurent_top (n : ℕ) : elementaryLaurent n n = uniformLaurent n 1 := by
  apply Subtype.ext
  change polynomialToLaurent n (MvPolynomial.esymm (Fin n) ℂ n) =
    AddMonoidAlgebra.single (fun _ : Fin n => (1:ℤ)) 1
  have hp : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [MvPolynomial.esymm,hp,Finset.sum_singleton,map_prod]
  simp_rw [polynomialToLaurent_X]
  rw [prod_single_torus]
  congr 1
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

private def ordinaryEsymm (n : ℕ) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial.symmetricSubalgebra (Fin n) ℂ :=
  MvPolynomial.esymmAlgEquiv (σ := Fin n) ℂ (by simp)

private theorem ordinaryEsymm_X {n : ℕ} (i : Fin n) :
    ordinaryEsymm n (MvPolynomial.X i) =
      ⟨MvPolynomial.esymm (Fin n) ℂ (i.val+1),MvPolynomial.esymm_isSymmetric (Fin n) ℂ _⟩ := by
  apply (ordinaryEsymm n).symm.injective
  rw [AlgEquiv.symm_apply_apply,ordinaryEsymm,MvPolynomial.esymmAlgEquiv_symm_apply]

private def exponentElementaryMonoidHom (n : ℕ) :
    Multiplicative (SatakeExponents n) →* SymmetricLaurent (n+1) where
  toFun a := uniformLaurent (n+1) a.toAdd.2 *
    ∏ i : Fin n, elementaryLaurent (n+1) (n-i.val) ^ a.toAdd.1 i
  map_one' := by simp [uniformLaurent_zero]
  map_mul' a b := by
    change uniformLaurent (n+1) (a.toAdd.2+b.toAdd.2) *
        (∏ i : Fin n, elementaryLaurent (n+1) (n-i.val) ^ (a.toAdd.1+b.toAdd.1) i) =
      (uniformLaurent (n+1) a.toAdd.2 * ∏ i : Fin n, elementaryLaurent (n+1) (n-i.val) ^ a.toAdd.1 i) *
      (uniformLaurent (n+1) b.toAdd.2 * ∏ i : Fin n, elementaryLaurent (n+1) (n-i.val) ^ b.toAdd.1 i)
    simp only [uniformLaurent_add,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
    ac_rfl

@[no_expose]
def exponentToSymmetricLaurent (n : ℕ) : SatakeExponentAlgebra n →ₐ[ℂ] SymmetricLaurent (n+1) :=
  AddMonoidAlgebra.lift ℂ (SymmetricLaurent (n+1)) (SatakeExponents n) (exponentElementaryMonoidHom n)

theorem exponentToSymmetricLaurent_central (n : ℕ) (m : ℤ) :
    exponentToSymmetricLaurent n (centralExponentMonomial n m) = uniformLaurent (n+1) m := by
  rw [centralExponentMonomial,exponentToSymmetricLaurent,AddMonoidAlgebra.lift_single,one_smul]
  change uniformLaurent (n+1) m * (∏ i : Fin n, elementaryLaurent (n+1) (n-i.val) ^ (0:ℕ)) = _
  simp

theorem exponentToSymmetricLaurent_noncentral (n : ℕ) (i : Fin n) :
    exponentToSymmetricLaurent n (AddMonoidAlgebra.single (Pi.single i 1,0) 1) =
      elementaryLaurent (n+1) (n-i.val) := by
  rw [exponentToSymmetricLaurent,AddMonoidAlgebra.lift_single,one_smul]
  change uniformLaurent (n+1) 0 *
    (∏ j : Fin n, elementaryLaurent (n+1) (n-j.val) ^ (Pi.single i 1 : Fin n → ℕ) j) = _
  rw [uniformLaurent_zero,one_mul,Finset.prod_eq_single i]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne h,pow_zero]
  · simp

private theorem exponentToSymmetricLaurent_polynomial (n : ℕ) (p : MvPolynomial (Fin (n+1)) ℂ) :
    exponentToSymmetricLaurent n (polynomialToExponents n p) =
      symmetricPolynomialToLaurent (n+1) (ordinaryEsymm (n+1) p) := by
  have he : (exponentToSymmetricLaurent n).comp (polynomialToExponents n) =
      (symmetricPolynomialToLaurent (n+1)).comp (ordinaryEsymm (n+1)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [polynomialToExponents_X_last,exponentToSymmetricLaurent_central,ordinaryEsymm_X]
      exact (elementaryLaurent_top (n+1)).symm
    · rw [polynomialToExponents_X_castSucc,exponentToSymmetricLaurent_noncentral,ordinaryEsymm_X]
      have hj : n-j.rev.val = j.val+1 := by rw [Fin.val_rev]; have := j.isLt; omega
      rw [hj]
      rfl
  exact congrArg (fun h : MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] SymmetricLaurent (n+1) => h p) he

private theorem exponentToSymmetricLaurent_ker (n : ℕ) (f : SatakeExponentAlgebra n)
    (hf : exponentToSymmetricLaurent n f = 0) : f = 0 := by
  obtain ⟨m,p,hp⟩ := exponentAlgebra_clear f
  have hs : symmetricPolynomialToLaurent (n+1) (ordinaryEsymm (n+1) p) = 0 := by
    rw [← exponentToSymmetricLaurent_polynomial,hp,map_mul,hf,mul_zero]
  have hz : p = 0 := by
    apply (ordinaryEsymm (n+1)).injective
    apply symmetricPolynomialToLaurent_injective
    rw [hs,map_zero,map_zero]
  have hr : centralExponentMonomial n (m:ℤ) * f = 0 := by
    rw [← hp,hz,map_zero]
  calc
    f = centralExponentMonomial n (-(m:ℤ)) * (centralExponentMonomial n (m:ℤ) * f) := by
      rw [← mul_assoc,← centralExponentMonomial_add,neg_add_cancel,centralExponentMonomial_zero,one_mul]
    _ = 0 := by rw [hr,mul_zero]

theorem exponentToSymmetricLaurent_bijective (n : ℕ) :
    Function.Bijective (exponentToSymmetricLaurent n) := by
  constructor
  · intro f g h
    apply sub_eq_zero.mp
    apply exponentToSymmetricLaurent_ker
    rw [map_sub,h,sub_self]
  · intro f
    obtain ⟨m,p,hp⟩ := symmetricLaurent_clear f
    let q := (ordinaryEsymm (n+1)).symm p
    refine ⟨centralExponentMonomial n (-(m:ℤ)) * polynomialToExponents n q,?_⟩
    rw [map_mul,exponentToSymmetricLaurent_central,exponentToSymmetricLaurent_polynomial]
    have hq : ordinaryEsymm (n+1) q = p := (ordinaryEsymm (n+1)).apply_symm_apply p
    rw [hq,hp,← mul_assoc,← uniformLaurent_add,neg_add_cancel,uniformLaurent_zero,one_mul]

def exponentSymmetricLaurentEquiv (n : ℕ) :
    SatakeExponentAlgebra n ≃ₐ[ℂ] SymmetricLaurent (n+1) :=
  AlgEquiv.ofBijective (exponentToSymmetricLaurent n) (exponentToSymmetricLaurent_bijective n)

private theorem uniformLaurent_natPow (n m : ℕ) :
    uniformLaurent n (m : ℤ) = uniformLaurent n 1 ^ m := by
  induction m with
  | zero => exact uniformLaurent_zero n
  | succ m ih => rw [Nat.cast_succ, uniformLaurent_add, ih, pow_succ]

theorem symmetricLaurent_ext_esymm {D : Type*} [Semiring D] [Algebra ℂ D]
    {n : ℕ} (A B : SymmetricLaurent (n + 1) →ₐ[ℂ] D)
    (h : ∀ i : Fin (n + 1), A (elementaryLaurent (n + 1) (i.val + 1)) =
      B (elementaryLaurent (n + 1) (i.val + 1))) : A = B := by
  let E := ordinaryEsymm (n + 1)
  have hE (i : Fin (n + 1)) : symmetricPolynomialToLaurent (n + 1) (E (MvPolynomial.X i)) =
      elementaryLaurent (n + 1) (i.val + 1) := by
    rw [show E (MvPolynomial.X i) = _ from ordinaryEsymm_X i]
    rfl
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

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
