/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.PrimaryIndices
public import TruthMines.Core.Algebra.BrauerGroup.FixedDegree

/-!
# Primary decomposition of central division algebras

Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
first edition, Proposition 4.5.16: a central division algebra is
isomorphic to the tensor product of its prime-primary central
division factors, with exact prime-power degrees and uniqueness up
to algebra isomorphism. All factors here are native central simple
algebras whose nonzero elements are units, and the tensor product
is the actual iterated tensor algebra, not just a product of classes.
-/

@[expose] public noncomputable section

open TruthMines.Core.GroupTheory

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K : Type u} [Field K]

/-- The actual index-square formula for a native central simple
algebra consisting of units and zero. Its ring structure is
unchanged when equipped with the native division-ring structure. -/
theorem brauerIndex_sq_of_isUnit_or_eq_zero (A : CSA.{u,u} K)
    (h : ∀ a : A, IsUnit a ∨ a = 0) :
    brauerIndex (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K)^2 = Module.finrank K A := by
  let : DivisionRing A := DivisionRing.ofIsUnitOrEqZero h
  have hclass : (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K) =
      Quotient.mk _ (divisionCSA K A) :=
    Quotient.sound (brauerEquivalent_of_algEquiv (AlgEquiv.refl : A ≃ₐ[K] divisionCSA K A))
  rw [hclass]
  exact brauerIndex_sq_divisionCSA

variable (x : _root_.BrauerGroup.{u,u} K)

local notation "P" => Nat.primeFactors (orderOf x)

/-- A primary division family for an actual Brauer class consists
of genuine central division algebras with primary classes and
whose actual tensor product has the given class. The exact degrees
are consequences, not part of this predicate. -/
structure IsPrimaryDivisionFamily (A : P → CSA.{u,u} K) : Prop where
  division : ∀ (p : P) (a : A p), IsUnit a ∨ a = 0
  primary : ∀ p : P, ∃ n : ℕ,
    (Quotient.mk _ (A p) : _root_.BrauerGroup.{u,u} K)^((p:ℕ)^n) = 1
  tensor_class : (Quotient.mk _ (tensorCSAFamily K A) : _root_.BrauerGroup.{u,u} K) = x

variable {x}

/-- Every prime-primary division family has the uniquely specified
Brauer class at each prime. The annihilating power need not be
specified in advance. -/
theorem IsPrimaryDivisionFamily.class_eq {A : P → CSA.{u,u} K}
    (h : IsPrimaryDivisionFamily x A) (p : P) :
    (Quotient.mk _ (A p) : _root_.BrauerGroup.{u,u} K) = brauerPrimaryPart x p := by
  have hp := h.tensor_class
  rw [tensorCSAFamily_class] at hp
  exact cyclicPrimaryPart_unique x (brauerGroup_isOfFinOrder x).orderOf_pos.ne'
    (fun p => Quotient.mk _ (A p)) h.primary hp p

/-- The exact period of every primary division factor. -/
theorem IsPrimaryDivisionFamily.orderOf_class {A : P → CSA.{u,u} K}
    (h : IsPrimaryDivisionFamily x A) (p : P) :
    orderOf (Quotient.mk _ (A p) : _root_.BrauerGroup.{u,u} K) =
      (p:ℕ)^(orderOf x).factorization p := by
  rw [h.class_eq p,brauerPrimaryPart_orderOf]

/-- The exact square dimension of every primary division factor. -/
theorem IsPrimaryDivisionFamily.finrank {A : P → CSA.{u,u} K}
    (h : IsPrimaryDivisionFamily x A) (p : P) :
    Module.finrank K (A p) = ((p:ℕ)^(brauerIndex x).factorization p)^2 := by
  rw [← brauerIndex_sq_of_isUnit_or_eq_zero (A p) (h.division p),h.class_eq p,
    brauerPrimaryPart_index]

/-- The actual tensor algebra has precisely the square dimension
of the division representative of the original class. -/
theorem IsPrimaryDivisionFamily.tensor_finrank {A : P → CSA.{u,u} K}
    (h : IsPrimaryDivisionFamily x A) :
    Module.finrank K (tensorCSAFamily K A) = (brauerIndex x)^2 := by
  rw [tensorCSAFamily_finrank]
  have he : (∏ p : P, Module.finrank K (A p)) =
      ∏ p : P,(brauerIndex (brauerPrimaryPart x p))^2 := by
    apply Finset.prod_congr rfl
    intro p _
    rw [h.finrank p,brauerPrimaryPart_index]
  rw [he,Finset.prod_pow,← brauerIndex_primary_prod]

/-- Conversely the usual formulation in terms of prime-power
division degrees gives a primary division family. -/
theorem IsPrimaryDivisionFamily.of_degrees {A : P → CSA.{u,u} K}
    (hdiv : ∀ (p : P) (a : A p), IsUnit a ∨ a = 0)
    (hdeg : ∀ p : P, ∃ n : ℕ, Module.finrank K (A p) = ((p:ℕ)^n)^2)
    (ht : (Quotient.mk _ (tensorCSAFamily K A) : _root_.BrauerGroup.{u,u} K) = x) :
    IsPrimaryDivisionFamily x A := by
  refine ⟨hdiv,?_,ht⟩
  intro p
  obtain ⟨n,hn⟩ := hdeg p
  let y : _root_.BrauerGroup.{u,u} K := Quotient.mk _ (A p)
  have he : brauerIndex y = (p:ℕ)^n := by
    apply Nat.pow_left_injective (n := 2) (by decide)
    exact (brauerIndex_sq_of_isUnit_or_eq_zero (A p) (hdiv p)).trans hn
  have hd := brauerPeriod_dvd_index y
  rw [he] at hd
  exact ⟨n,orderOf_dvd_iff_pow_eq_one.mp hd⟩

variable (x) in
/-- The actual canonical prime-primary division family of a
Brauer class exists, including the trivial class and empty family. -/
theorem exists_primaryDivisionFamily :
    ∃ A : P → CSA.{u,u} K, IsPrimaryDivisionFamily x A := by
  have h (p : P) : ∃ A : CSA.{u,u} K,
      (∀ a : A, IsUnit a ∨ a = 0) ∧
      (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K) = brauerPrimaryPart x p := by
    obtain ⟨D,hD,hAlg,hFin,hCent,hd,hx⟩ :=
      exists_centralDivisionRepresentative_index (brauerPrimaryPart x p)
    let : DivisionRing D := hD
    let : Algebra K D := hAlg
    let : FiniteDimensional K D := hFin
    let : Algebra.IsCentral K D := hCent
    refine ⟨divisionCSA K D,?_,hx.symm⟩
    intro a
    by_cases ha : (a : D) = 0
    · exact Or.inr ha
    · let b : D := a
      have hb : b ≠ 0 := ha
      have hu : IsUnit b := isUnit_iff_ne_zero.mpr hb
      exact Or.inl hu
  choose A hA using h
  refine ⟨A,fun p => (hA p).1,?_,?_⟩
  · intro p
    refine ⟨(orderOf x).factorization p,?_⟩
    rw [(hA p).2,← brauerPrimaryPart_orderOf x p,pow_orderOf_eq_one]
  · rw [tensorCSAFamily_class]
    calc
      _ = ∏ p : P, brauerPrimaryPart x p :=
        Finset.prod_congr rfl (fun p _ => (hA p).2)
      _ = x := brauerPrimaryPart_prod x

/-- Gille–Szamuely Proposition 4.5.16, existence: every actual
central division algebra is the genuine finite tensor product of
central division algebras having its exact primary degrees.
This is an algebra isomorphism, not only a Brauer relation. -/
theorem exists_primaryDivisionTensorDecomposition (K D : Type u) [Field K]
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [Algebra.IsCentral K D] :
    ∃ A : Nat.primeFactors (orderOf (Quotient.mk _ (divisionCSA K D) :
        _root_.BrauerGroup.{u,u} K)) → CSA.{u,u} K,
      IsPrimaryDivisionFamily (Quotient.mk _ (divisionCSA K D)) A ∧
      Nonempty (D ≃ₐ[K] tensorCSAFamily K A) := by
  let x : _root_.BrauerGroup.{u,u} K := Quotient.mk _ (divisionCSA K D)
  obtain ⟨A,hA⟩ := exists_primaryDivisionFamily x
  refine ⟨A,hA,?_⟩
  have hdim : Module.finrank K (divisionCSA K D) = Module.finrank K (tensorCSAFamily K A) := by
    change Module.finrank K D = _
    rw [hA.tensor_finrank]
    exact brauerIndex_sq_divisionCSA.symm
  exact exists_algEquiv_of_brauerEquivalent_finrank_eq (divisionCSA K D) (tensorCSAFamily K A)
    (Quotient.exact hA.tensor_class.symm) hdim

/-- The usual degree-indexed form of Proposition 4.5.16. The
prime factors are precisely those of the given division degree,
and every factor has its corresponding exact prime-power degree. -/
theorem exists_primaryDivisionTensorDecomposition_degree (K D : Type u) [Field K]
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [Algebra.IsCentral K D]
    {d : ℕ} (hd : Module.finrank K D = d^2) :
    ∃ A : d.primeFactors → CSA.{u,u} K,
      (∀ p, (∀ a : A p, IsUnit a ∨ a = 0) ∧
        Module.finrank K (A p) = ((p:ℕ)^d.factorization p)^2) ∧
      Nonempty (D ≃ₐ[K] tensorCSAFamily K A) := by
  let x : _root_.BrauerGroup.{u,u} K := Quotient.mk _ (divisionCSA K D)
  have he : brauerIndex x = d := by
    apply Nat.pow_left_injective (n := 2) (by decide)
    exact brauerIndex_sq_divisionCSA.trans hd
  have hp : d.primeFactors = (orderOf x).primeFactors := by
    rw [← he,brauerIndex_primeFactors_eq]
  rw [hp]
  obtain ⟨A,hA,hIso⟩ := exists_primaryDivisionTensorDecomposition K D
  refine ⟨A,fun p => ⟨hA.division p,?_⟩,hIso⟩
  rw [hA.finrank p]
  change ((p:ℕ)^(brauerIndex x).factorization p)^2 = _
  rw [he]

/-- Gille–Szamuely Proposition 4.5.16, uniqueness: any two such
families (including families specified by prime-power degrees via
`of_degrees`) have algebra-isomorphic factors at every prime. -/
theorem primaryDivisionFamily_unique {A B : P → CSA.{u,u} K}
    (hA : IsPrimaryDivisionFamily x A) (hB : IsPrimaryDivisionFamily x B) (p : P) :
    Nonempty (A p ≃ₐ[K] B p) := by
  apply exists_algEquiv_of_brauerEquivalent_finrank_eq
  · exact Quotient.exact ((hA.class_eq p).trans (hB.class_eq p).symm)
  · rw [hA.finrank p,hB.finrank p]

end TruthMines.Core.Algebra.BrauerGroup
