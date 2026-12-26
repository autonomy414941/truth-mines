/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RealClosed.QuadraticClosure
public import TruthMines.Core.FieldTheory.RealClosed.PrimeDegreeClosure
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.IndexNormal

/-!
# Artin–Schreier's classification of finite separable closures

A finite nontrivial separable closure is necessarily quadratic and the
ground field is real closed. Every prime divisor of the group order
gives a prime-degree separable closure of a fixed field, so the order
is a power of two. A subgroup of order four would yield a quadratic
real closed field over a smaller field with a nontrivial finite-order
automorphism, contradicting the unique-ordering rigidity theorem.
-/

@[expose] public noncomputable section

open IntermediateField

namespace TruthMines.Core.FieldTheory.RealClosed

set_option backward.isDefEq.respectTransparency false

universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [IsSepClosure K L]
    [FiniteDimensional K L]

omit [FiniteDimensional K L] in
/-- Every finite subgroup of prime cardinality of an absolute Galois
group has order two and is the Galois group over a real closed field. -/
theorem primeSubgroup_card_eq_two (p : ℕ) [Fact p.Prime]
    (H : Subgroup (L ≃ₐ[K] L)) [Finite H] (hH : Nat.card H = p) : p = 2 := by
  let E := fixedField H
  letI : IsSepClosure E L :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K E L⟩
  letI := Fintype.ofFinite H
  have hdeg : Module.finrank E L = p := by
    rw [← hH,Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card H L
  letI : FiniteDimensional E L := FiniteDimensional.of_finrank_pos (hdeg.symm ▸ (Fact.out : p.Prime).pos)
  exact primeDegree_sepClosure_eq_two E L p hdeg

/-- An absolute Galois group of finite order has cardinality either
one or two (Artin–Schreier). -/
theorem finite_sepClosure_degree_one_or_two :
    Module.finrank K L = 1 ∨ Module.finrank K L = 2 := by
  classical
  let G := L ≃ₐ[K] L
  have hcard : Nat.card G = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdiv : Nat.card G ∣ 2 ^ Nat.card G := by
    apply (Nat.dvd_pow_self_iff (NeZero.out : Nat.card G ≠ 0) (by decide)).2
    intro p hp
    obtain ⟨hpp,hpdvd,_⟩ := Nat.mem_primeFactors.mp hp
    letI : Fact p.Prime := ⟨hpp⟩
    obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime p (n := 1)
      (by simpa using hpdvd : p^1 ∣ Nat.card G)
    have he := primeSubgroup_card_eq_two K L p H (by simpa using hH)
    rw [he]
    simp [Nat.prime_two]
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdiv
  rcases r with _ | _ | r
  · left
    rw [← hcard,hr]; rfl
  · right
    rw [← hcard,hr]; rfl
  · exfalso
    have h4 : 2^2 ∣ Nat.card G := by
      rw [hr]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime 2 (n := 2) h4
    let F := fixedField H
    letI : FiniteDimensional F L := FiniteDimensional.right K F L
    letI : IsSepClosure F L :=
      ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K F L⟩
    have hdegF : Module.finrank F L = 4 := (finrank_fixedField_eq_card H).trans hH
    let G' := L ≃ₐ[F] L
    have hcard' : Nat.card G' = 4 := (IsGalois.card_aut_eq_finrank F L).trans hdegF
    obtain ⟨J,hJ⟩ := Sylow.exists_subgroup_card_pow_prime 2 (n := 1)
      (by rw [hcard']; decide : 2^1 ∣ Nat.card G')
    have hidx : J.index = 2 := by
      have h := J.card_mul_index
      rw [hJ,hcard'] at h
      omega
    letI : J.Normal := J.normal_of_index_eq_two hidx
    let E := fixedField J
    letI : FiniteDimensional E L := FiniteDimensional.right F E L
    letI : FiniteDimensional F E := FiniteDimensional.left F E L
    letI : IsSepClosure E L :=
      ⟨IsSepClosure.sep_closed F, Algebra.isSeparable_tower_top_of_isSeparable F E L⟩
    letI : IsGalois F E := IsGalois.of_fixedField_normal_subgroup J
    have hdegE : Module.finrank E L = 2 := (finrank_fixedField_eq_card J).trans hJ
    have hne := primeDegree_sepClosure_ne_characteristic E L 2 hdegE
    letI : IsRealClosed E := isRealClosed_of_quadratic_sepClosure hdegE hne
    have hFE : Module.finrank F E = 2 := by
      rw [finrank_eq_fixingSubgroup_index,fixingSubgroup_fixedField]
      exact hidx
    have hGE : Nat.card (E ≃ₐ[F] E) = 2 := (IsGalois.card_aut_eq_finrank F E).trans hFE
    obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' (G := E ≃ₐ[F] E) 2 (by rw [hGE])
    have hs : σ^2 = 1 := hσ ▸ pow_orderOf_eq_one σ
    have hs' : σ.toRingEquiv^2 = 1 := congrArg AlgEquiv.toRingEquiv hs
    have he := ringEquiv_eq_one_of_pow_eq_one E σ.toRingEquiv 2 (by decide) hs'
    have he' : σ = 1 := by
      apply AlgEquiv.ext
      intro x
      exact congrArg (fun f : E ≃+* E => f x) he
    simp [he'] at hσ

/-- Every field with a finite nontrivial separable closure is real
closed; no characteristic restriction is assumed. -/
theorem isRealClosed_of_finite_sepClosure (h : Module.finrank K L ≠ 1) : IsRealClosed K := by
  have hdeg := (finite_sepClosure_degree_one_or_two K L).resolve_left h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isRealClosed_of_quadratic_sepClosure hdeg
    (primeDegree_sepClosure_ne_characteristic K L 2 hdeg)

omit [FiniteDimensional K L] in
/-- Every finite subgroup of an arbitrary absolute Galois group has
order one or two. Any subgroup of order two fixes a real closed field. -/
theorem finiteSubgroup_card_one_or_two (H : Subgroup (L ≃ₐ[K] L)) [Finite H] :
    Nat.card H = 1 ∨ Nat.card H = 2 := by
  let E := fixedField H
  letI : IsSepClosure E L :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K E L⟩
  letI := Fintype.ofFinite H
  have hdeg : Module.finrank E L = Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card H L
  letI : FiniteDimensional E L := FiniteDimensional.of_finrank_pos (hdeg.symm ▸ Nat.card_pos)
  simpa only [hdeg] using finite_sepClosure_degree_one_or_two E L

omit [FiniteDimensional K L] in
theorem realClosed_fixedField_of_card_two (H : Subgroup (L ≃ₐ[K] L)) [Finite H]
    (hH : Nat.card H = 2) : IsRealClosed (fixedField H) := by
  let E := fixedField H
  letI : IsSepClosure E L :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K E L⟩
  letI := Fintype.ofFinite H
  have hdeg : Module.finrank E L = Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card H L
  letI : FiniteDimensional E L := FiniteDimensional.of_finrank_pos (hdeg.symm ▸ Nat.card_pos)
  apply isRealClosed_of_finite_sepClosure E L
  rw [hdeg,hH]
  decide

omit [FiniteDimensional K L] in
/-- A finite absolute Galois group, whether or not finite dimension
of the separable closure has been supplied, has order one or two. -/
theorem finite_absoluteGalois_card [Finite (L ≃ₐ[K] L)] :
    Nat.card (L ≃ₐ[K] L) = 1 ∨ Nat.card (L ≃ₐ[K] L) = 2 := by
  simpa only [Subgroup.card_top] using
    finiteSubgroup_card_one_or_two K L (⊤ : Subgroup (L ≃ₐ[K] L))

omit [FiniteDimensional K L] in
/-- A nontrivial torsion element of any absolute Galois group is an
involution, the torsion form of the Artin–Schreier theorem. -/
theorem orderOf_eq_two_of_finite_order (σ : L ≃ₐ[K] L)
    (hσ : IsOfFinOrder σ) (hne : σ ≠ 1) : orderOf σ = 2 := by
  letI : Finite (Subgroup.zpowers σ) := hσ.finite_zpowers
  have h := finiteSubgroup_card_one_or_two K L (Subgroup.zpowers σ)
  rw [Nat.card_zpowers] at h
  exact h.resolve_left (fun he => hne (orderOf_eq_one_iff.mp he))

end TruthMines.Core.FieldTheory.RealClosed
